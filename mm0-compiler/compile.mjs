// Both compilers consume the same bytes. This host binds their result to the
// independent MM0 and PTS-rk checkers before replacing the output file.
import { execFileSync } from "node:child_process";
import { mkdtempSync, readFileSync, renameSync, rmSync, statSync, writeFileSync } from "node:fs";
import { dirname, join, resolve } from "node:path";
import { verificationLimits, VerificationLimit, verifyTarget, verifySource } from "./verification.mjs";

const limit = 1048576;
class CompilerLimit extends Error {}

function readSource(path) {
  const size = statSync(path).size;
  if (!size || size > limit) throw new Error("Source input outside the 1 MiB limit");
  return readFileSync(path);
}

// Ignore the optional MMB debug index during translation. Verify the
// original bytes, including their original framing, against the source.
function proofStream(proof) {
  if (proof.length < 40 || proof.readBigUInt64LE(32) === 0n) return proof;
  const index = proof.readBigUInt64LE(32);
  let at = proof.readUInt32LE(24);
  if (at < 40 || BigInt(at) >= index || index > BigInt(proof.length - 8))
    throw new Error("Invalid indexed MMB framing");
  const end = Number(index);
  while (at < end) {
    const tag = proof[at];
    if (tag === 0 && at + 5 <= proof.length) {
      const stripped = Buffer.alloc(at + 5);
      proof.copy(stripped, 0, 0, at + 1);
      stripped.writeBigUInt64LE(0n, 32);
      return stripped;
    }
    const width = [0, 1, 2, 4][tag >>> 6];
    if (!width || width > end - at - 1) break;
    const size = proof.readUIntLE(at + 1, width);
    if (size < width + 1 || size > end - at) break;
    at += size;
  }
  throw new Error("Missing MMB proof terminator before the index");
}

async function moduleAt(dir, name) {
  const bytes = readFileSync(join(dir, name + ".wasm"));
  return (await WebAssembly.instantiate(bytes)).instance.exports;
}

function writeInputs(module, parts) {
  const memory = new Uint8Array(module.memory.buffer);
  let pos = 0;
  for (const part of parts) {
    memory.set(part, pos);
    pos += part.length;
  }
}

function readResult(module, size, address, description, exhausted) {
  if (size === -1 && exhausted) throw new CompilerLimit(exhausted);
  if (size === 0) throw new Error(description);
  if (size < 0 || size > limit || address + size > module.memory.buffer.byteLength)
    throw new Error("Invalid compiler output length");
  return Buffer.from(new Uint8Array(module.memory.buffer, address, size));
}

function call(module, operation, parts, address, description, exhausted) {
  writeInputs(module, parts);
  return readResult(module, module[operation](...parts.map(part => part.length)), address, description, exhausted);
}

async function bindingWasm(dir, spec, name, proof, profile) {
  const calls = profile !== "binding", concrete = profile === "binding-concrete";
  const signature = await moduleAt(dir, "binding-signature");
  writeInputs(signature, [spec, name]);
  const ordinal = (concrete ? signature.readConcrete : signature.read)(spec.length, name.length);
  if (ordinal < 0) throw new Error("Invalid public signature or missing theorem");
  const mmb = await moduleAt(dir, "binding-mmb");
  writeInputs(mmb, [proof]);
  const read = concrete ? mmb.readConcrete : calls ? mmb.readCalls : mmb.read;
  const normalized = readResult(mmb, read(proof.length, ordinal), limit,
    "Invalid proof stream for the binding profile", "MM0 proof exceeds the 1 MiB normalized stream limit");
  return call(await moduleAt(dir, "binding"), calls ? "linkCalls" : "link", [normalized], 2 * limit,
    "Could not elaborate the dependency telescope", "PTS-rk certificate exceeds the 1 MiB output limit");
}

async function wasm(dir, spec, name, proof, profile) {
  if (profile.startsWith("binding"))
    return bindingWasm(dir, spec, name, proof, profile);
  const prefix = profile === "nonbinding" ? "nonbinding-" : "";
  const signature = call(await moduleAt(dir, prefix + "signature"), "read", [spec, name], limit,
    "Invalid public signature or missing theorem");
  const rows = call(await moduleAt(dir, prefix + "mmb"), "read", [proof], limit,
    "Invalid proof stream for the selected profile");
  const linker = profile === "nonbinding" ? "nonbinding" : "compiler";
  return call(await moduleAt(dir, linker), "link", [signature, rows], 2 * limit,
    "Public statement and proof disagree, or certificate outside the selected profile");
}

function jvm(dir, spec, name, proof, profile) {
  const frame = [];
  for (const bytes of [spec, name, proof]) {
    const length = Buffer.alloc(4);
    length.writeUInt32BE(bytes.length);
    frame.push(length, bytes);
  }
  const java = process.env.JAVA_HOME ? join(process.env.JAVA_HOME, "bin/java") : "java";
  try { return execFileSync(java, ["-jar", join(dir, "compiler.jar"), profile], {
    input: Buffer.concat(frame), stdio: ["pipe", "pipe", "pipe"],
  }); }
  catch (error) {
    if (error.status === 2) throw new CompilerLimit(error.stderr.toString().trim());
    throw error;
  }
}

async function compile(args) {
  if (args.length < 5 || args.length > 7)
    throw new Error("Usage: node compile.mjs BUILD SPEC.mm0 PROOF.mmb THEOREM OUTPUT [wasm|jvm] [projection|nonbinding|binding|binding-calls|binding-concrete]");
  const [dir, specPath, proofPath, theorem, output, backend = "wasm", profile = "projection"] = args;
  if (backend !== "wasm" && backend !== "jvm") throw new Error("Unknown compiler backend");
  if (!["projection", "nonbinding", "binding", "binding-calls", "binding-concrete"].includes(profile)) throw new Error("Unknown compiler profile");
  const destination = statSync(output, {throwIfNoEntry: false});
  if (destination && [specPath, proofPath].some(path => {
    const source = statSync(path);
    return source.dev === destination.dev && source.ino === destination.ino;
  })) throw new Error("Output must be distinct from both source inputs");
  const spec = readSource(specPath), proof = readSource(proofPath), name = Buffer.from(theorem);
  if (!name.length || spec.length + name.length > limit || proof.length > limit)
    throw new Error("Input outside the compiler's size bounds");
  const limits = verificationLimits();
  const pair = await (backend === "wasm" ? wasm : jvm)(dir, spec, name, proofStream(proof), profile);

  verifyTarget(join(dir, "checker-bounded.wasm"), pair, limits, profile.startsWith("binding-") ? "split-lets" : "whole");
  verifySource(spec, proof, profile.startsWith("binding"), limits);

  const staging = mkdtempSync(join(dirname(resolve(output)), ".mm0-output-"));
  try {
    const next = join(staging, "pair.bin");
    writeFileSync(next, pair);
    renameSync(next, output);
  } finally { rmSync(staging, {recursive: true, force: true}); }
}

try { await compile(process.argv.slice(2)); }
catch (error) {
  console.error(error.message);
  process.exitCode = error instanceof VerificationLimit || error instanceof CompilerLimit ? 2 : 1;
}
