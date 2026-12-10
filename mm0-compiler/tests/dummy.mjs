import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { mkdtempSync, readFileSync, writeFileSync } from "node:fs";
import { join, resolve } from "node:path";
import { fileURLToPath } from "node:url";
import { app, arrow, encode, lam, pi, u0 } from "./target.mjs";

const [build] = process.argv.slice(2);
assert.ok(build, "usage: node dummy.mjs BUILD_DIR");
const work = mkdtempSync(join(resolve(build), "proof-dummy-"));
const fixtures = fileURLToPath(new URL("./fixtures/", import.meta.url));
const mmb = join(work, "dummy.mmb");
execFileSync(process.env.MM0RS || "mm0-rs",
  ["compile", "--strip", "-W", join(fixtures, "dummy.mm1"), mmb], {stdio: "pipe"});
execFileSync(process.env.MM0C || "mm0-c", [mmb], {input: readFileSync(join(fixtures, "dummy.mm0"))});

// Read the literal selected body and pin one Dummy and both actual Thm calls.
const file = readFileSync(mmb);
function cmd(offset) {
  const byte = file[offset];
  const width = [0, 1, 2, 4][byte >>> 6];
  return { op: byte & 63, operand: width ? file.readUIntLE(offset + 1, width) : 0, next: offset + 1 + width };
}
let start = file.readUInt32LE(24);
while (cmd(start).op !== 6) {
  const statement = cmd(start);
  assert.ok(statement.operand > 0 && start + statement.operand < file.length);
  start += statement.operand;
}
const theorem = cmd(start);
const body = [];
for (let i = theorem.next; i < start + theorem.operand;) {
  const instruction = cmd(i);
  if (instruction.op === 0x13 || instruction.op === 0x14) body.push([instruction.op, instruction.operand]);
  i = instruction.next;
}
assert.deepEqual(body, [[0x13, 1], [0x14, 0], [0x14, 1]]);

const prov = code => app("Pr", code);
const at = x => prov(app("atom", x));
const fields = [
  ["W", u0], ["Pr", arrow("W", u0)], ["D", u0], ["atom", arrow("D", "W")], ["truth", "W"],
  ["point", pi([["x", "D"]], at("x"))],
  ["discharge", pi([["x", "D"]], arrow(at("x"), prov("truth")))],
];
const K = pi(fields, prov("truth"));
const bottom = pi([["E", u0]], "E");
const specialize = lam([["t", K], ["E", u0]],
  app("t", u0, lam([["A", u0]], "A"), "E", lam([["x", "E"]], "E"), "E",
    lam([["x", "E"]], "x"), lam([["x", "E"], ["h", "E"]], "h")));

const nonempty = [...fields, ["d", "D"]];
const repaired = lam(nonempty, app("discharge", "d", app("point", "d")));
const module = await WebAssembly.compile(readFileSync(join(build, "checker.wasm")));
for (const [name, term, type] of [
  ["reduce-to-bottom", specialize, arrow(K, bottom)],
  ["with-inhabitant", repaired, pi(nonempty, prov("truth"))],
]) {
  const bytes = Buffer.concat([encode(term), encode(type)]);
  const { exports: checker } = await WebAssembly.instantiate(module);
  const position = checker.prepare(bytes.length);
  assert.notEqual(position, 0);
  new Uint8Array(checker.memory.buffer, position, bytes.length).set(bytes);
  assert.equal(checker.check(), 1, name);
  writeFileSync(join(work, name + ".bin"), bytes);
}
console.log("Proof-level dummy: MM0 accepts the source. PTS-rk checks the reduction to Bottom and the repair with an inhabitant.", work);
