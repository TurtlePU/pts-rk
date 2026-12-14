// Export a checked native pair, then authenticate and read the serialized
// proof independently of the input pair before publishing the artifacts.
import {spawnSync} from "node:child_process";
import {linkSync, mkdirSync, mkdtempSync, readFileSync, rmdirSync, rmSync, statSync, unlinkSync, writeFileSync} from "node:fs";
import {dirname,join} from "node:path";
import {readPackage} from "./read.mjs";
import {certificateLimit, verificationLimits, VerificationLimit, verifyTarget} from "../verification.mjs";

function extracted(reader,args,input,limits) {
  const result = spawnSync(join(reader,"read"),args,{
    input, timeout:limits.timeoutMs, killSignal:"SIGKILL", maxBuffer:certificateLimit,
  });
  if (result.error?.code === "ETIMEDOUT") throw new VerificationLimit(args[0]+" timed out");
  if (result.error?.code === "ENOBUFS") throw new VerificationLimit(args[0]+" exceeded the output limit");
  if (result.error) throw result.error;
  if (result.status === 2) throw new VerificationLimit(result.stderr.toString().trim());
  if (result.status !== 0) throw Error(result.stderr.toString().trim() || "Hilbert reference program failed");
  return result.stdout;
}

async function roundtrip(compiler, reader, path, destination) {
  if (statSync(path).size > certificateLimit) throw new VerificationLimit("Native input exceeds 1 MiB");
  const input = readFileSync(path);
  const limits = verificationLimits();
  verifyTarget(join(compiler,"checker-bounded.wasm"),input,limits);
  const scratch = mkdtempSync(join(dirname(destination),".hilbert-export-"));
  try {
    const mmb = join(scratch,"theorem.mmb");
    const claim = extracted(reader,["--export",mmb],input,limits);
    const base = readFileSync(new URL("../rocq/theories/CombinatoryLogic-rk/CombinatoryPTS-rk.mm0",import.meta.url));
    const spec = Buffer.concat([base,Buffer.from("\ntheorem certified: $ "),claim,Buffer.from(" $;\n")]);
    const proof = readFileSync(mmb);
    if (!input.equals(extracted(reader,["--read-export"],proof,limits)))
      throw Error("Reference byte readback differs from the native input");
    for (const backend of ["wasm","jvm"]) {
      const {pair} = await readPackage(compiler,reader,spec,proof,"certified",undefined,backend);
      if (!input.equals(pair)) throw Error(backend+" readback differs from the native input");
    }
    writeFileSync(join(scratch,"theorem.mm0"),spec);
    mkdirSync(destination);
    const published = [];
    try {
      for (const name of ["theorem.mm0","theorem.mmb"]) {
        const path = join(destination,name);
        linkSync(join(scratch,name),path);
        published.push(path);
      }
    } catch (e) {
      for (const path of published) unlinkSync(path);
      rmdirSync(destination);
      throw e;
    }
  } finally { rmSync(scratch,{recursive:true,force:true}); }
}

try {
  const args = process.argv.slice(2);
  if (args.length !== 4)
    throw Error("Usage: node roundtrip.mjs COMPILER_BUILD READER_BUILD NATIVE_PAIR NEW_DIRECTORY");
  await roundtrip(...args);
} catch (e) {
  console.error(e.message);
  process.exitCode = e instanceof VerificationLimit ? 2 : 1;
}
