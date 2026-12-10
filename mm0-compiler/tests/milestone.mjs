import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { existsSync, mkdtempSync, readFileSync, symlinkSync, writeFileSync } from "node:fs";
import { join, resolve } from "node:path";

const [buildArg, compilerArg] = process.argv.slice(2);
assert.ok(buildArg && compilerArg, "usage: node milestone.mjs BUILD_DIR COMPILER_DIR");
const build = resolve(buildArg);
const cli = join(resolve(compilerArg), "compile.mjs");
const work = mkdtempSync(join(build, "projection-m1-"));
console.log("M1 fixtures:", work);

function run(program, args, input) {
  const proc = spawnSync(program, args, { input, encoding: "utf8", timeout: 30000 });
  if (proc.error) throw proc.error;
  assert.equal(proc.signal, null, `${program} terminated by ${proc.signal}`);
  return proc;
}
function status(proc, expected, label) {
  assert.equal(proc.status, expected, `${label}: ${proc.stderr}\n${proc.stdout}`);
}

const rows = {
  head: { params: 2, hyps: [0, 1], pick: 0 },
  tail: { params: 2, hyps: [0, 1], pick: 1 },
  middle: { params: 3, hyps: [1, 2, 0], pick: 1 },
  later: { params: 2, hyps: [1, 0, 1], pick: 2 },
  wide: { params: 130, hyps: Array.from({ length: 130 }, (_, i) => i), pick: 129 },
};

// Literal annotated binder domains and bodies. In middle, C is #1 at
// the second hypothesis and #3 at the goal. In later, the two Y proofs
// have indices 2 and 0, and only the latter is the selected proof.
const gold = {
  head: ["030000 030000 030101000000 030101000000 0101000000",
         "040000 040000 040101000000 040101000000 0103000000"],
  tail: ["030000 030000 030101000000 030101000000 0100000000",
         "040000 040000 040101000000 040101000000 0102000000"],
  middle: ["030000 030000 030000 030101000000 030101000000 030104000000 0101000000",
           "040000 040000 040000 040101000000 040101000000 040104000000 0103000000"],
  later: ["030000 030000 030100000000 030102000000 030102000000 0100000000",
          "040000 040000 040100000000 040102000000 040102000000 0103000000"],
};
// Every one of the 130 distinct parameters is used in order. At its
// hypothesis binder each parameter is #129. Under all 260 binders the
// last hypothesis is #0 and its type is #130. These are target indices;
// the source proof selects heap slot 259.
gold.wide = [
  "030000".repeat(130) + "030181000000".repeat(130) + "0100000000",
  "040000".repeat(130) + "040181000000".repeat(130) + "0182000000",
];
function pair(name) {
  return gold[name].map(part => Buffer.from(part.replaceAll(" ", ""), "hex"));
}

function makeFixture(label, order, vars) {
  const stem = join(work, label);
  const signature = ["strict provable sort wff;"];
  const proof = [...signature];
  for (const name of order) {
    const { params, hyps, pick } = rows[name];
    const head = `theorem ${name} (${vars.slice(0, params).join(" ")}: wff)`;
    const formula = i => `$ ${vars[i]} $`;
    const goal = formula(hyps[pick]);
    signature.push(`${head}: ${[...hyps.map(formula), goal].join(" > ")};`);
    const labels = hyps.map((_, i) => (i === pick ? "h" : "_h") + i);
    const binders = hyps.map((v, i) => `(${labels[i]}: ${formula(v)})`).join(" ");
    proof.push(`pub ${head} ${binders}: ${goal} = '${labels[pick]};`);
  }
  writeFileSync(stem + ".mm0", signature.join("\n") + "\n");
  writeFileSync(stem + ".mm1", proof.join("\n") + "\n");
  status(run(process.env.MM0RS || "mm0-rs", ["compile", "--strip", "-W", stem + ".mm1", stem + ".mmb"]), 0, label);
  return { spec: stem + ".mm0", mmb: stem + ".mmb" };
}
const original = makeFixture("original", ["head", "tail", "middle", "later"], ["A", "B", "C"]);
const reordered = makeFixture("reordered", ["later", "middle", "tail", "head"], ["X", "Y", "Z"]);
function verify({ spec, mmb }) {
  return run(process.env.MM0C || "mm0-c", [mmb], readFileSync(spec));
}

const module = await WebAssembly.compile(readFileSync(join(build, "checker.wasm")));
async function check(bytes) {
  const { exports: checker } = await WebAssembly.instantiate(module);
  const address = checker.prepare(bytes.length);
  new Uint8Array(checker.memory.buffer, address, bytes.length).set(bytes);
  return checker.check();
}
let attempt = 0;
async function request(files, name, accepted, priorOutput = null) {
  for (const backend of ["jvm", "wasm"]) {
    const out = join(work, `case-${++attempt}-${backend}.bin`);
    if (priorOutput !== null) writeFileSync(out, priorOutput);
    const proc = run(process.execPath, [cli, build, files.spec, files.mmb, name, out, backend]);
    if (accepted) {
      status(proc, 0, name + "/" + backend);
      const actual = readFileSync(out);
      assert.deepEqual(actual, Buffer.concat(pair(name)), name + "/" + backend);
      assert.equal(await check(actual), 1, name);
    } else {
      assert.notEqual(proc.status, 0, `accepted invalid request ${name}/${backend}`);
      if (priorOutput !== null) {
        assert.deepEqual(readFileSync(out), priorOutput, "refused request modified existing output");
      } else {
        assert.equal(existsSync(out), false, "refused request produced a certificate");
      }
    }
  }
}

for (const files of [original, reordered]) {
  status(verify(files), 0, files.spec);
  for (const name of ["head", "tail", "middle", "later"]) await request(files, name, true);
}
const wide = makeFixture("wide", ["wide"], Array.from({ length: 130 }, (_, i) => "V" + i));
status(verify(wide), 0, wide.spec);
// A single public theorem ends with Ref16 259, END, stream terminator
// and four read-ahead zeroes. This also pins the operand width in the test.
assert.equal(readFileSync(wide.mmb).subarray(-9).toString("hex"), "920301000000000000");
await request(wide, "wide", true);
assert.equal(await check(Buffer.concat([pair("head")[0], pair("tail")[1]])), 0);
const [escaped, middleType] = pair("middle");
escaped.writeUInt32LE(6, escaped.length - 4); // Six binders permit indices 0 through 5.
assert.equal(await check(Buffer.concat([escaped, middleType])), 0);
await request(original, "nonexistent", false, Buffer.from("keep existing artifact")); // Only the compiler takes a name.

// A directory alias can make a different output spelling overwrite the source.
const alias = join(work, "source-alias");
symlinkSync(work, alias, "dir");
const sourceBytes = readFileSync(original.spec);
for (const backend of ["jvm", "wasm"]) {
  const proc = run(process.execPath, [cli, build, original.spec, original.mmb,
    "middle", join(alias, "original.mm0"), backend]);
  assert.notEqual(proc.status, 0, "accepted the source itself as the output");
  assert.deepEqual(readFileSync(original.spec), sourceBytes);
  attempt++;
}

async function invalid(label, change) {
  const spec = readFileSync(original.spec, "utf8");
  const mmb = readFileSync(original.mmb);
  const changed = change(spec, mmb);
  const files = { spec: join(work, label + ".mm0"), mmb: join(work, label + ".mmb") };
  writeFileSync(files.spec, changed.spec ?? spec);
  writeFileSync(files.mmb, changed.mmb ?? mmb);
  status(verify(files), 255, label);
  await request(files, "middle", false);
}
await invalid("other-conclusion", spec => {
  const changed = spec.replace(/(theorem later[^\n]*> )\$ B \$;/, "$1$ A $;");
  assert.notEqual(spec, changed);
  return { spec: changed };
});
await invalid("bad-magic", (_, mmb) => { mmb[0] = 0; return { mmb }; });
await invalid("wrong-unifier", (_, mmb) => {
  // Redirect head to the in-bounds tail record of equal arity. Its
  // hypotheses agree, but its conclusion and unification stream differ.
  const table = mmb.readUInt32LE(20);
  const second = mmb.readUInt32LE(table + 8 + 4);
  assert.notEqual(second, mmb.readUInt32LE(table + 4));
  mmb.writeUInt32LE(second, table + 4);
  return { mmb };
});
console.log("Projection M1 passed:", attempt, "CLI calls on JVM and Wasm");
