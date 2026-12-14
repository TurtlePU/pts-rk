import { spawnSync } from "node:child_process";
import { constants as bufferLimits } from "node:buffer";
import { closeSync, existsSync, fstatSync, mkdtempSync, openSync, readFileSync, readSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { fileURLToPath } from "node:url";

export const verificationDefaults = Object.freeze({timeoutMs: 4000, memoryMiB: 64});
export const certificateLimit = 1024 * 1024;
const worker = fileURLToPath(new URL("checker-worker.mjs", import.meta.url));

export class VerificationLimit extends Error {}

function setting(env, name, fallback, maximum) {
  const value = env[name] ?? String(fallback);
  if (!/^[0-9]+$/.test(value) || Number(value) < 1 || Number(value) > maximum)
    throw new Error(`${name} must be an integer from 1 to ${maximum}`);
  return Number(value);
}

export function verificationLimits(env = process.env) {
  return {
    timeoutMs: setting(env, "MM0_VERIFY_TIMEOUT_MS", verificationDefaults.timeoutMs, 0x7fffffff),
    memoryMiB: setting(env, "PTSRK_CHECK_MEMORY_MIB", verificationDefaults.memoryMiB, 4096),
  };
}

export function releaseLimits(env = process.env) {
  return {
    input: setting(env, "MM0_MAX_INPUT_BYTES", 64 * 1024 * 1024, bufferLimits.MAX_LENGTH),
    output: setting(env, "MM0_MAX_OUTPUT_BYTES", 64 * 1024 * 1024, bufferLimits.MAX_LENGTH),
    depth: setting(env, "MM0_MAX_PARSE_DEPTH", 65536, 0x7fffffff),
  };
}

export function budget(size, limit, what) {
  if (size > limit) throw new VerificationLimit(`${what} exceeds the configured budget of ${limit}`);
}

// Check size before allocating, then require exactly that many bytes through EOF.
export function readBounded(path, limit) {
  const fd = openSync(path, "r");
  try {
    const {size} = fstatSync(fd);
    budget(size, limit, path);
    const bytes = Buffer.alloc(size);
    for (let at = 0; at < size;) {
      const n = readSync(fd, bytes, at, size - at);
      if (!n) throw new Error(`Input shortened while reading ${path}`);
      at += n;
    }
    if (readSync(fd, Buffer.alloc(1))) throw new Error(`Input grew while reading ${path}`);
    return bytes;
  } finally { closeSync(fd); }
}

// Each verifier runs outside the compiler process. The deadline covers the
// entire invocation, including startup, and applies to the parser control too.
function run(program, args, input, limits, stage, captureStdout = false) {
  const result = spawnSync(program, args, {
    input,
    stdio: ["pipe", captureStdout ? "pipe" : "ignore", "pipe"],
    encoding: "utf8",
    timeout: limits.timeoutMs,
    killSignal: "SIGKILL",
    maxBuffer: certificateLimit,
  });
  if (result.error?.code === "ETIMEDOUT")
    throw new VerificationLimit(`${stage} timed out after ${limits.timeoutMs} ms`);
  if (result.error?.code === "ENOBUFS")
    throw new VerificationLimit(`${stage} exceeded the diagnostic output limit`);
  // A checker can reject the prefix or exhaust memory before it reads stdin.
  // In that case the child exit status explains the broken input pipe.
  if (result.error && !(result.error.code === "EPIPE" && result.status > 0))
    throw new Error(`${stage}: ${result.error.message}`);
  if (result.status === null) throw new Error(`${stage} stopped with signal ${result.signal}`);
  return result;
}

export function verifyTarget(path, pair, limits = verificationLimits(), mode = "whole") {
  budget(pair.length, certificateLimit, "Native target certificate");
  if (!pair.length) throw new Error("Empty target certificate");
  const stage = "PTS-rk verification";
  const result = run(process.execPath, [worker, path, String(limits.memoryMiB * 16), mode], pair, limits, stage);
  if (result.status === 2)
    throw new VerificationLimit(`${stage} exceeded the ${limits.memoryMiB} MiB Wasm memory budget`);
  if (result.status === 3)
    throw new VerificationLimit(`${stage} exceeded the checker call stack`);
  if (result.status === 1)
    throw new Error("PTS-rk rejected the subject at the requested type");
  if (result.status !== 0) throw new Error(`${stage} failed: ${result.stderr.trim()}`);
}

export function verifyExplicit(bytes, limits = verificationLimits(), backend = process.env.MM0_EXPLICIT_BACKEND ?? "wasm") {
  if (backend !== "wasm" && backend !== "jvm") throw new Error("Unknown explicit checker backend");
  const runner = fileURLToPath(new URL("../explicit/tools/run.mjs", import.meta.url));
  const bundledJar = fileURLToPath(new URL("../explicit/bin/kernels.jar", import.meta.url));
  const jar = process.env.EXPLICIT_CHECKER_JAR ?? (existsSync(bundledJar) ? bundledJar :
    fileURLToPath(new URL("../explicit/_build/kernels/kernels.jar", import.meta.url)));
  const java = process.env.JAVA_HOME ? join(process.env.JAVA_HOME, "bin/java") : "java";
  const result = backend === "wasm"
    ? run(process.execPath, [`--wasm-max-mem-pages=${limits.memoryMiB * 16}`, runner, "check"], bytes, limits, "Explicit Wasm verification")
    : run(java, [`-Xmx${limits.memoryMiB}m`, "-jar", jar, "check"], bytes, limits, "Explicit JVM verification", true);
  if (backend === "wasm" ? result.status === 2 :
      result.status !== 0 && /(?:java\.lang\.(?:OutOfMemoryError|StackOverflowError)|Too small maximum heap|Could not reserve enough space)/.test(result.stderr + result.stdout))
    throw new VerificationLimit(`Explicit ${backend} verifier reached a resource limit`);
  if (result.status !== 0) throw new Error(`Explicit PTS-rk rejected the certificate: ${result.stderr.trim()}`);
}

export function verifySource(spec, proof, needsSpec, limits = verificationLimits()) {
  const scratch = mkdtempSync(join(tmpdir(), "mm0-verify-"));
  try {
    const snapshot = join(scratch, "proof.mmb");
    const verifier = process.env.MM0C || "mm0-c";
    writeFileSync(snapshot, proof);
    const result = run(verifier, [snapshot], spec, limits, "MM0 proof verification");
    if (result.status !== 0) {
      const diagnostic=result.stderr.trim();
      const reason=diagnostic.replace(/^(?:stmt: [^\n]*\n)?(?:cmd: [^\n]*\n)?(?:ucmd: [^\n]*\n)?\s*/,"")
        .split("\n",1)[0].replace(/^at [A-Za-z_][A-Za-z_0-9]*: /,"");
      const cap=/^(stack|heap|store|hypothesis stack|unify stack|unify heap|parser store|Input buffer|trie|variable number|prec assoc) overflow$/.exec(reason);
      if (cap) throw new VerificationLimit(`MM0 verifier exhausted its ${cap[1]}`);
      throw new Error(`MM0 rejected the public specification or the proof: ${diagnostic.slice(0,4000)}`);
    }
    if (needsSpec) {
      // Check the verifier build on a fixed, authentic proof. A failed
      // control on the full input would make mm0-c pretty-print the entire
      // last proof, even for an otherwise valid multi-megabyte input.
      const control = fileURLToPath(new URL("fixtures/projections.mmb", import.meta.url));
      const publicText = readFileSync(new URL("fixtures/projections.mm0", import.meta.url));
      const mismatched = Buffer.concat([publicText, Buffer.from("\nsort compilerProbe;\n")]);
      const probe = run(verifier, [control], mismatched, limits, "MM0 specification control");
      if (probe.status === 0 || !/\n(?:at [^\n]+: )?expecting a sort\r?\n/.test(probe.stderr))
        throw new Error("Binding compilation requires mm0-c with specification parsing enabled");
    }
  } finally { rmSync(scratch, {recursive: true, force: true}); }
}
