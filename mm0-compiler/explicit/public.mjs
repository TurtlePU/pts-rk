import {execFileSync} from "node:child_process";
import {readFileSync} from "node:fs";
import {join} from "node:path";
import {publicRows} from "./nonbinding.mjs";
import {certificateLimit} from "../verification.mjs";

export async function readPublic(build, spec, name, backend = "wasm") {
  if (!name.length || name.length + spec.length > certificateLimit)
    throw new Error("Public source or selector outside the reader budget");
  let words;
  if (backend === "jvm") {
    const frame = [];
    for (const part of [spec, name]) {
      const length = Buffer.alloc(4);
      length.writeUInt32BE(part.length); frame.push(length,part);
    }
    const java = process.env.JAVA_HOME ? join(process.env.JAVA_HOME,"bin/java") : "java";
    words = execFileSync(java, ["-jar",join(build,"compiler.jar"),"explicit-public"],
                         {input:Buffer.concat(frame), maxBuffer:certificateLimit});
  } else {
    const wasm = readFileSync(join(build,"nonbinding-signature.wasm"));
    const {instance} = await WebAssembly.instantiate(wasm);
    const {memory, read} = instance.exports;
    const input = new Uint8Array(memory.buffer);
    input.set(spec); input.set(name,spec.length);
    const size = read(spec.length,name.length);
    if (!size || size > certificateLimit) throw new Error("Invalid nonbinding public specification or theorem");
    words = Buffer.from(memory.buffer,certificateLimit,size);
  }
  return publicRows(words);
}
