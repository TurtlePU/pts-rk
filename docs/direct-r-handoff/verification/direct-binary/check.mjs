import {readFileSync} from "node:fs";
import {createHash} from "node:crypto";
const [wasm, file, expected, prefix] = process.argv.slice(2);
const {instance} = await WebAssembly.instantiate(readFileSync(wasm));
const {memory, prepare, check} = instance.exports;
const data = readFileSync(file);
const start = prepare(data.length);
new Uint8Array(memory.buffer, start, data.length).set(data);
let normal;
if (prefix) {
  const subject = data.subarray(0, Number(prefix));
  const address = prepare(subject.length);
  new Uint8Array(memory.buffer, address, subject.length).set(subject);
  const pos = instance.exports.run();
  if (!pos) throw Error("failed normalization");
  normal = createHash("sha256").update(Buffer.from(memory.buffer,pos,instance.exports.size())).digest("hex");
  const pair = prepare(data.length);
  new Uint8Array(memory.buffer,pair,data.length).set(data);
}
const before = performance.now();
const result = check();
console.log(JSON.stringify({result, normal, bytes:data.length, memory_bytes:memory.buffer.byteLength,
                            check_ms:Math.round(performance.now()-before)}));
if (result !== Number(expected)) process.exitCode = 1;
