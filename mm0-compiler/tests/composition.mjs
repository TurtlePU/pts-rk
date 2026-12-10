import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { mkdtempSync, readFileSync, writeFileSync } from "node:fs";
import { join, resolve } from "node:path";
import { fileURLToPath } from "node:url";
import { app, arrow, encode, lam, pi, u0, u1 } from "./target.mjs";

const [buildArg, compilerArg] = process.argv.slice(2);
assert.ok(buildArg && compilerArg, "usage: node composition.mjs BUILD_DIR COMPILER_DIR");
const build = resolve(buildArg);
const cli = join(resolve(compilerArg), "compile.mjs");
const work = mkdtempSync(join(build, "composition-"));
const fixtures = fileURLToPath(new URL("./fixtures/", import.meta.url));
const spec = join(fixtures, "composition.mm0");
const mmb = join(work, "composition.mmb");
console.log("M2 fixtures:", work);

function run(program, args, input) {
  const proc = spawnSync(program, args, { input, encoding: "utf8", timeout: 30000 });
  if (proc.error) throw proc.error;
  assert.equal(proc.signal, null, `${program} terminated by ${proc.signal}`);
  return proc;
}
function status(proc, expected, label) {
  assert.equal(proc.status, expected, `${label}: ${proc.stderr}\n${proc.stdout}`);
}
function verify(specPath, proofPath, expected) {
  status(run(process.env.MM0C || "mm0-c", [proofPath], readFileSync(specPath)), expected, specPath);
}
status(run(process.env.MM0RS || "mm0-rs",
  ["compile", "--strip", "-W", join(fixtures, "composition.mm1"), mmb]), 0, "MM1 compilation");
verify(spec, mmb, 0);

const holds = p => app("PrW", p);
const fnProof = (a, b) => app("PrF", app("imp", a, b));
const schema = [
  ["W", u0], ["PrW", arrow("W", u0)], ["F", u0], ["PrF", arrow("F", u1)],
  ["imp", arrow("W", arrow("W", "F"))],
  ["mp", pi([["a", "W"], ["b", "W"], ["f", fnProof("a", "b")], ["x", holds("a")]], holds("b"))],
];
const abstractArgs = [
  ["P", "W"], ["Q", "W"], ["R", "W"], ["p", holds("P")],
  ["pq", fnProof("P", "Q")], ["qr", fnProof("Q", "R")],
];
const abstractType = encode(pi([...schema, ...abstractArgs], holds("R")));
const abstractWitness = encode(lam([...schema, ...abstractArgs],
  app("mp", "Q", "R", "qr", app("mp", "P", "Q", "pq", "p"))));
const one = [["a", "W"], ["b", "W"], ["f", fnProof("a", "b")], ["x", holds("a")]];
const withOne = body => app(lam([["one", pi(one, holds("b"))]], body),
  lam(one, app("mp", "a", "b", "f", "x")));
const choose = [["a", "W"], ["l", holds("a")], ["r", holds("a")]];
const withChoose = body => app(lam([["choose", pi(choose, holds("a"))]], body),
  lam(choose, "r"));
const q = app("one", "P", "Q", "pq", "p");
const subjects = {
  direct: abstractWitness,
  two: encode(lam(schema, withOne(lam(abstractArgs, app("one", "Q", "R", "qr", q))))),
  shared: encode(lam(schema, withOne(withChoose(lam(abstractArgs,
    app("one", "Q", "R", "qr", app("choose", "Q", q, q))))))),
};
const ordinaryArgs = [
  ["P", u0], ["Q", u0], ["R", u0], ["p", "P"],
  ["pq", arrow("P", "Q")], ["qr", arrow("Q", "R")],
];
const ordinaryType = encode(pi(ordinaryArgs, "R"));
const wrongGoal = encode(pi(ordinaryArgs, "Q"));
const concrete = [
  u0, lam([["a", u0]], "a"), u1, lam([["b", u1]], "b"),
  lam([["a", u0], ["b", u0]], arrow("a", "b")),
  lam([["a", u0], ["b", u0], ["f", arrow("a", "b")], ["x", "a"]], app("f", "x")),
];
const specialize = term => encode(app(term, ...concrete));
const checker = await WebAssembly.compile(readFileSync(join(build, "checker.wasm")));
async function check(term, type, verdict) {
  const { exports: instance } = await WebAssembly.instantiate(checker);
  const bytes = Buffer.concat([term, type]);
  const address = instance.prepare(bytes.length);
  new Uint8Array(instance.memory.buffer, address, bytes.length).set(bytes);
  assert.equal(instance.check(), verdict);
}
await check(abstractWitness, abstractType, 1);
await check(specialize(abstractWitness), ordinaryType, 1);
await check(specialize(abstractWitness), wrongGoal, 0);

// The real theorem bodies contain two calls each. Confine the edit to the
// public two body and switch its inner call from one to keep. Both are earlier
// local theorems with identical argument and premise lists.
const binary = readFileSync(mmb);
let offset = binary.readUInt32LE(24);
const publicBodies = [];
while (binary[offset] !== 0) {
  const start = offset;
  const command = binary[offset++];
  assert.equal(command >>> 6, 1, "expected the pinned fixture's one-byte statement length");
  const span = binary[offset++];
  assert.ok(span >= 2 && start + span <= binary.length);
  if ((command & 63) === 6) publicBodies.push([offset, start + span]);
  offset = start + span;
}
assert.equal(publicBodies.length, 3);
function proofCommands([begin, end]) {
  const commands = [];
  for (let cursor = begin; cursor < end;) {
    const command = binary[cursor++];
    const width = [0, 1, 2, 4][command >>> 6];
    assert.ok(cursor + width <= end);
    commands.push({ op: command & 63, index: width ? binary.readUIntLE(cursor, width) : 0, cursor, width });
    cursor += width;
  }
  return commands;
}
const theoremCalls = span => proofCommands(span).filter(command => command.op === 0x14);
const localCalls = theoremCalls(publicBodies[0]);
assert.deepEqual(localCalls.map(call => call.index), [2, 2], "two calls of local one");
assert.deepEqual(theoremCalls(publicBodies[1]).map(call => call.index), [0, 0], "two direct calls of mp");
const sharedCommands = proofCommands(publicBodies[2]);
assert.deepEqual(sharedCommands.filter(command => command.op === 0x15).map(command => command.index), [2],
  "save the first call of one");
assert.equal(sharedCommands.filter(command => command.op === 0x12 && command.index === 6).length, 1,
  "one use from the stack and one from the heap");
assert.equal(localCalls[0].width, 1);
const damaged = Buffer.from(binary);
damaged[localCalls[0].cursor] = 1;
const wrongMmb = join(work, "wrong-local.mmb");
writeFileSync(wrongMmb, damaged);
verify(spec, wrongMmb, 255);

const original = readFileSync(spec, "utf8");
const changed = original.replace("theorem two (P Q R: wff): $ P $", "theorem two (P Q R: wff): $ Q $");
assert.notEqual(changed, original);
const wrongSpec = join(work, "wrong-premise.mm0");
writeFileSync(wrongSpec, changed);
verify(wrongSpec, mmb, 255);

for (const name of ["two", "direct", "shared"]) {
  let first = null;
  for (const backend of ["jvm", "wasm"]) {
    const out = join(work, name + "-" + backend + ".bin");
    const invoke = (s, b) => run(process.execPath, [cli, build, s, b, name, out, backend, "nonbinding"]);
    status(invoke(spec, mmb), 0, name + "/" + backend);
    const pair = readFileSync(out);
    assert.deepEqual(pair, Buffer.concat([subjects[name], abstractType]), "literal proof and abstract classifier");
    const term = pair.subarray(0, -abstractType.length);
    await check(term, abstractType, 1);
    const specialized = specialize(term);
    await check(specialized, ordinaryType, 1);
    await check(specialized, wrongGoal, 0);
    if (first) assert.deepEqual(pair, first, "backend disagreement");
    first = pair;
    if (backend === "wasm")
      writeFileSync(join(work, name + "-arrows.bin"), Buffer.concat([specialized, ordinaryType]));
    for (const [s, b] of [[wrongSpec, mmb], [spec, wrongMmb]]) {
      assert.notEqual(invoke(s, b).status, 0);
      assert.deepEqual(readFileSync(out), pair, "rejection changed the published certificate");
    }
  }
}
console.log("Direct, local-lemma and saved-proof compositions passed at the abstract and specialized classifiers.");
