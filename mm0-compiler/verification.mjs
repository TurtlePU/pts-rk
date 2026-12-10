import { spawnSync } from "node:child_process";
import { mkdtempSync, rmSync, writeFileSync } from "node:fs";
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

// Each verifier runs outside the compiler process. The deadline covers the
// entire invocation, including startup, and applies to the parser control too.
function run(program, args, input, limits, stage) {
  const result = spawnSync(program, args, {
    input,
    stdio: ["pipe", "ignore", "pipe"],
    encoding: "utf8",
    timeout: limits.timeoutMs,
    killSignal: "SIGKILL",
    maxBuffer: certificateLimit,
  });
  if (result.error?.code === "ETIMEDOUT")
    throw new VerificationLimit(`${stage} timed out after ${limits.timeoutMs} ms`);
  if (result.error?.code === "ENOBUFS")
    throw new VerificationLimit(`${stage} exceeded the diagnostic output limit`);
  if (result.error) throw new Error(`${stage}: ${result.error.message}`);
  if (result.status === null) throw new Error(`${stage} stopped with signal ${result.signal}`);
  return result;
}

export function verifyTarget(path, pair, limits = verificationLimits(), mode = "whole") {
  if (!pair.length || pair.length > certificateLimit)
    throw new Error("Target certificate outside the 1 MiB limit");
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

export function verifySource(spec, proof, needsSpec, limits = verificationLimits()) {
  const scratch = mkdtempSync(join(tmpdir(), "mm0-verify-"));
  try {
    const snapshot = join(scratch, "proof.mmb");
    const verifier = process.env.MM0C || "mm0-c";
    writeFileSync(snapshot, proof);
    const result = run(verifier, [snapshot], spec, limits, "MM0 proof verification");
    if (result.status !== 0)
      throw new Error(`MM0 rejected the public specification or the proof: ${result.stderr.trim().slice(0, 4000)}`);
    if (needsSpec) {
      // Some builds of mm0-c ignore stdin. An extra declaration after the
      // full authenticated specification must be refused.
      const mismatched = Buffer.concat([spec, Buffer.from("\nsort compilerProbe;\n")]);
      if (run(verifier, [snapshot], mismatched, limits, "MM0 specification control").status === 0)
        throw new Error("Binding compilation requires mm0-c with specification parsing enabled");
    }
  } finally { rmSync(scratch, {recursive: true, force: true}); }
}
