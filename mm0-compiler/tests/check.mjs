import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { delimiter, join } from "node:path";
import { execFileSync } from "node:child_process";

const [out, fixtures] = process.argv.slice(2);
const read = (dir, file) => readFileSync(join(dir, file));
async function wasm(name) {
  return (await WebAssembly.instantiate(read(out, name))).instance.exports;
}
const compiler = await wasm("compiler.wasm");
const checker = await wasm("checker.wasm");
function encode(binder, n, index) {
  const size = compiler.encode(binder, n, index);
  return Buffer.from(new Uint8Array(compiler.memory.buffer, 0, size));
}
function verdict(term, type) {
  const pair = Buffer.concat([term, type]);
  const start = checker.prepare(pair.length);
  new Uint8Array(checker.memory.buffer, start, pair.length).set(pair);
  return checker.check();
}

const types = [];
const terms = [];
const queries = [];
function observed(tag, n, i) {
  const result = encode(tag, n, i);
  queries.push({ args: [tag, n, i], hex: result.toString("hex") });
  return result;
}
const goals = {
  P: "0400000400000401010000000401010000000103000000",
  Q: "0400000400000401010000000401010000000102000000"
};
for (const [i, name] of ["first", "second"].entries()) {
  const goal = ["P", "Q"][i];
  const term = observed(3, 2, i);
  const type = observed(4, 2, i);
  assert.equal(type.toString("hex"), goals[goal]);
  assert.equal(verdict(term, type), 1);
  const expected = read(fixtures, name + ".bin");
  assert.deepEqual(Buffer.concat([term, type]), expected);
  for (const backend of ["wasm", "jvm"]) {
    const target = join(out, name + "-" + backend + ".bin");
    execFileSync(process.execPath, [join(fixtures, "..", "compile.mjs"), out,
      join(fixtures, "projections.mm0"), join(fixtures, "projections.mmb"), name, target, backend]);
    assert.deepEqual(readFileSync(target), expected);
  }
  terms.push(term); types.push(type);
}
assert.equal(verdict(terms[0], types[1]), 0);
assert.equal(verdict(terms[1], types[0]), 0);

for (const n of [1, 3, 7, 129, 255]) {
  for (const i of new Set([0, Math.floor(n / 2), n - 1])) {
    const term = observed(3, n, i);
    const type = observed(4, n, i);
    assert.equal(term.length, 9 * n + 5);
    assert.equal(type.readUInt32LE(type.length - 4), 2 * n - 1 - i);
    // Keep the live normalization test small; the two large cases exercise
    // the emitter and four-byte indices independently of checker resources.
    if (n <= 7) assert.equal(verdict(term, type), 1);
  }
}
for (const args of [[2,2,0],[5,2,0],[3,0,0],[4,-1,0],[3,256,1],[4,2,-1],[3,2,2]])
  assert.equal(observed(...args).length, 0);
const input = queries.map(q => q.args.join(" ") + "\n").join("");
const jvm = execFileSync(process.env.JAVA_HOME ? join(process.env.JAVA_HOME, "bin/java") : "java",
  ["-cp", [join(out, "compiler.jar"), join(out, "rows.jar")].join(delimiter), "ptsrk.mmzero.compiler.RowsKt"], { input, encoding: "utf8" });
assert.deepEqual(jvm.split(/\r?\n/), [...queries.map(q => q.hex), ""]);
console.log(`2 MM0 projections accepted at their public types; 2 crossed certificates rejected; ${queries.length} Kotlin/Wasm outputs agree.`);
