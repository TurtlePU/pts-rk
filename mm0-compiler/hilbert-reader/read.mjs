// Reference reader for the fixed, ground Hilbert profile. The public file
// determines the conclusion. A native pair, when supplied, pins the query.
import {execFileSync} from "node:child_process";
import {createHash} from "node:crypto";
import {readFileSync, statSync} from "node:fs";
import {delimiter, join} from "node:path";
import {pathToFileURL} from "node:url";
import {verifySource, verifyTarget, VerificationLimit, certificateLimit as limit} from "../verification.mjs";

const base = readFileSync(new URL("../rocq/theories/CombinatoryLogic-rk/CombinatoryPTS-rk.mm0", import.meta.url));
const baseHash = "07e6954ee3f8f046ed12ee05f64a276e6e5c9e488678e791b05e2943a5a95e0b";
const publicTheorem = /^[ \n]*theorem[ \n]+([A-Za-z_][A-Za-z0-9_]*)[ \n]*:[ \n]*\$[ ()A-Za-z0-9_\n]+\$[ \n]*;[ \n]*$/;
const options = {maxBuffer:limit, timeout:30000, stdio:["pipe","pipe","pipe"]};

function child(command, args, input) {
  try {
    return execFileSync(command,args,{...options,input,killSignal:"SIGKILL"});
  } catch (e) {
    if (e.status === 2 || e.code === "ETIMEDOUT" || e.code === "ENOBUFS")
      throw new VerificationLimit(e.stderr?.toString().trim() || e.message);
    throw e;
  }
}

async function wasmIntake(compiler,spec,bytes,proof) {
  const load = async module => (await WebAssembly.instantiate(
    readFileSync(join(compiler, module + ".wasm")))).instance.exports;
  const selector = await load("binding-signature");
  new Uint8Array(selector.memory.buffer).set(Buffer.concat([spec,bytes]));
  const ordinal = selector.read(spec.length,bytes.length);
  if (ordinal !== 55) throw Error("Unexpected public theorem ordinal");
  const intake = await load("binding-mmb");
  new Uint8Array(intake.memory.buffer).set(proof);
  const size = intake.readCalls(proof.length,ordinal);
  if (size === -1) throw new VerificationLimit("Normalized proof exceeds 1 MiB");
  if (size <= 0 || size > limit) throw Error("Unsupported stripped MMB trace");
  return Buffer.from(intake.memory.buffer,limit,size);
}

export async function readPackage(compiler, reader, spec, proof, name, pin, backend = "wasm") {
  if (!["jvm","wasm"].includes(backend)) throw Error("Unknown Hilbert intake backend");
  if (!spec.length || !proof.length) throw Error("Empty Hilbert input");
  if (spec.length > limit || proof.length > limit) throw new VerificationLimit("Input exceeds 1 MiB");
  if (createHash("sha256").update(base).digest("hex") !== baseHash ||
      !spec.subarray(0,base.length).equals(base))
    throw Error("Reference theory mismatch");
  const suffix = spec.subarray(base.length).toString("latin1");
  if (publicTheorem.exec(suffix)?.[1] !== name)
    throw Error("Expected the selected ground theorem immediately after the reference theory");
  verifySource(spec, proof, true);

  const bytes = Buffer.from(name);
  if (spec.length + bytes.length > limit) throw new VerificationLimit("Selector input too large");
  const cp = [join(reader,"trace.jar"), join(compiler,"compiler.jar")].join(delimiter);
  const java = process.env.JAVA_HOME ? join(process.env.JAVA_HOME,"bin/java") : "java";
  const traceCommand = ["-cp",cp,"ptsrk.mmzero.compiler.TraceKt"];
  let words;
  if (backend === "jvm") {
    const frame = [];
    for (const part of [spec,bytes,proof]) {
      const length = Buffer.alloc(4);
      length.writeUInt32BE(part.length);
      frame.push(length,part);
    }
    words = child(java,[...traceCommand,"--intake"],Buffer.concat(frame));
  } else {
    words = await wasmIntake(compiler,spec,bytes,proof);
  }
  const trace = child(java,traceCommand,words);
  if (pin && statSync(pin).size > limit) throw new VerificationLimit("Native pin too large");
  const pair = child(join(reader,"read"),pin ? [pin] : [],trace);
  verifyTarget(join(compiler,"checker-bounded.wasm"),pair);
  return {pair, trace, words};
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  try {
    const args = process.argv.slice(2);
    let backend = "wasm";
    if (args.at(-2) === "--backend") backend = args.splice(-2)[1];
    if (args.length < 5 || args.length > 6)
      throw Error("Usage: node read.mjs COMPILER_BUILD READER_BUILD SPEC MMB NAME [PIN] [--backend jvm|wasm] > pair.bin");
    const [compiler, reader, spec, mmb, name, pin] = args;
    if ([spec,mmb].some(p => statSync(p).size > limit)) throw new VerificationLimit("Input too large");
    const result = await readPackage(compiler,reader,readFileSync(spec),readFileSync(mmb),name,pin,backend);
    process.stdout.write(result.pair);
  } catch (e) { console.error(e.message); process.exitCode = e instanceof VerificationLimit ? 2 : 1; }
}
