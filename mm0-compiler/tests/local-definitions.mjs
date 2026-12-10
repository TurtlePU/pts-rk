import assert from "node:assert/strict";
import {execFileSync, spawnSync} from "node:child_process";
import {mkdtempSync, readFileSync, writeFileSync} from "node:fs";
import {join, resolve} from "node:path";
import {app, arrow, encode, lam, pi, u0, u1} from "./target.mjs";

const [buildArg, compilerArg] = process.argv.slice(2);
assert.ok(buildArg && compilerArg, "usage: node local-definitions.mjs BUILD_DIR COMPILER_DIR");
const build = resolve(buildArg), compiler = resolve(compilerArg);
const work = mkdtempSync(join(build, "local-definitions-"));
const fixture = join(compiler, "tests", "fixtures", "local-definitions");
const spec = fixture + ".mm0", proof = join(work, "source.mmb");
execFileSync(process.env.MM0RS || "mm0-rs", ["compile", "--strip", "-W", fixture + ".mm1", proof]);
execFileSync(process.env.MM0C || "mm0-c", [proof], {input: readFileSync(spec)});
const mmb = readFileSync(proof);

function command(at) {
  const width = [0, 1, 2, 4][mmb[at] >>> 6];
  return {op: mmb[at] & 63, value: width ? mmb.readUIntLE(at + 1, width) : 0, after: at + 1 + width};
}
const statements = [];
for (let at = mmb.readUInt32LE(24); mmb[at] !== 0;) {
  const header = command(at), end = at + header.value;
  assert.ok(header.after <= end && end <= mmb.length - 5);
  statements.push({...header, at, end, bytes: mmb.subarray(at, end)});
  at = end;
}
assert.deepEqual(statements.map(row => row.op), [4, 4, 5, 5, 5, 6, 13, 13, 14, 6]);
const [earlyRow, wrapRow, aliasRow, helperRow, scopedRow] = statements.slice(5);
function body(row) {
  const commands = [];
  for (let at = row.after; at < row.end;) {
    const cmd = command(at);
    commands.push(cmd);
    at = cmd.after;
  }
  return commands;
}
assert.ok(body(wrapRow).some(cmd => cmd.op === 0x13), "definition introduces a fresh atom");
for (const row of [helperRow, scopedRow]) {
  const commands = body(row);
  assert.ok(commands.some(cmd => cmd.op === 0x1a), "congruence through the binder");
  assert.equal(commands.filter(cmd => cmd.op === 0x1b).length, 2, "both local definitions unfold");
}
assert.deepEqual(body(scopedRow).filter(cmd => cmd.op === 0x14).map(cmd => cmd.value), [1]);

// Independently encode the public statement and the private lemma's let.
const prov = f => app("Pr", f);
const all = (x, f) => app("all", lam([[x, "D"]], f));
const expandedBody = (p, q, x) => all("inner", app("conj", app(p, x), app("conj", q, app("atom", "inner"))));
const expanded = all("outer", expandedBody("P", "Q", "outer"));
const signature = [["D", u0], ["W", u0], ["Pr", arrow("W", u1)], ["all", arrow(arrow("D", "W"), "W")],
  ["atom", arrow("D", "W")], ["conj", arrow("W", arrow("W", "W"))], ["inhabited", "D"]];
const fields = [["x", "D"], ["d", "D"], ["P", arrow("D", "W")], ["Q", "W"], ["h", prov(expanded)]];
const wrap = lam([["wx", "D"], ["wp", arrow("D", "W")], ["wq", "W"]], expandedBody("wp", "wq", "wx"));
const meta = p => lam([["arg", "D"]], app(p, "arg"));
const alias = lam([["ax", "D"], ["ap", arrow("D", "W")], ["aq", "W"]], app(wrap, "ax", meta("ap"), "aq"));
const hiddenType = pi(fields, prov(all("outer", app(alias, "outer", meta("P"), "Q"))));
const withHelper = lam([["hidden", hiddenType]], lam(fields, app("hidden", "x", "d", meta("P"), "Q", "h")));
const subject = encode(lam(signature, app(withHelper, lam(fields, "h"))));
const classifier = encode(pi([...signature, ...fields], prov(expanded)));
const earlyFields = [...signature, ["A", "W"], ["h", prov("A")]];
const early = [encode(lam(earlyFields, "h")), encode(pi(earlyFields, prov("A")))];

const stock = await WebAssembly.compile(readFileSync(join(build, "checker.wasm")));
async function accepts(term, type) {
  const {exports: c} = await WebAssembly.instantiate(stock);
  const pair = Buffer.concat([term, type]);
  const pointer = c.prepare(pair.length);
  assert.notEqual(pointer, 0);
  new Uint8Array(c.memory.buffer, pointer, pair.length).set(pair);
  return c.check() === 1;
}
assert.ok(await accepts(subject, classifier));
assert.ok(await accepts(...early));
assert.equal(await accepts(subject, early[1]), false);

function save(name, bytes) {
  const path = join(work, name + ".mmb");
  writeFileSync(path, bytes);
  return path;
}
function withKind(row, kind) {
  const bytes = Buffer.from(row.bytes);
  bytes[0] = (bytes[0] & 192) | kind;
  return bytes;
}
function reorder(...middle) {
  return Buffer.concat([mmb.subarray(0, earlyRow.at), ...middle, mmb.subarray(scopedRow.at)]);
}
const invalid = [
  // The helper's header refers to alias before either definition is declared.
  save("forward", reorder(earlyRow.bytes, helperRow.bytes, wrapRow.bytes, aliasRow.bytes)),
  // A private term would occur in a public conclusion.
  save("public-leak", reorder(earlyRow.bytes, wrapRow.bytes, aliasRow.bytes, withKind(helperRow, 6))),
  // A public equation would reveal a private definition transitively.
  save("equation-leak", reorder(wrapRow.bytes, withKind(aliasRow, 5), earlyRow.bytes, helperRow.bytes)),
];
for (const backend of ["wasm", "jvm"]) {
  const out = join(work, backend + ".bin");
  const args = (name, source) =>
    [join(compiler, "compile.mjs"), build, spec, source, name, out, backend, "binding-calls"];
  for (const [name, expected] of [["early", early], ["scoped", [subject, classifier]]]) {
    execFileSync(process.execPath, args(name, proof));
    assert.deepEqual(readFileSync(out), Buffer.concat(expected), name + " annotated certificate");
  }
  for (const error of invalid) {
    const result = spawnSync(process.execPath, args("scoped", error), {encoding: "utf8"});
    if (result.error) throw result.error;
    assert.equal(result.status, 1, result.stderr);
    assert.match(result.stderr, /Invalid proof stream for the binding profile/);
    assert.deepEqual(readFileSync(out), Buffer.concat([subject, classifier]));
  }
}
console.log("Local definitions passed on both backends with the exact subject and public classifier.",
  subject.length, "+", classifier.length, "bytes");
console.log("Both backends refused the forward reference and both visibility leaks.");
console.log("Local-definition artifacts:", work);
