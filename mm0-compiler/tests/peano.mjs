import assert from "node:assert/strict";
import {execFileSync, spawnSync} from "node:child_process";
import {mkdtempSync, readFileSync, writeFileSync} from "node:fs";
import {join, resolve} from "node:path";
import {app, arrow, encode, lam, pi, u0} from "./target.mjs";
import {sha256} from "../release/tutorial.mjs";

const [buildArg, compilerArg, upstream] = process.argv.slice(2);
assert.ok(buildArg && compilerArg && upstream, "usage: node peano.mjs BUILD_DIR COMPILER_DIR MM0_SOURCE");
const build = resolve(buildArg), compiler = resolve(compilerArg);
const work = mkdtempSync(join(build, "peano-"));
const example = join(resolve(upstream), "examples", "peano");
function prefix(file, lines, digest) {
  const content = readFileSync(example + file, "utf8").split("\n").slice(0, lines).join("\n") + "\n";
  assert.equal(sha256(content), digest);
  return content;
}
const original = prefix(".mm0", 34, "98149e37137952a2ce39b21b22d64791f29ddb97645c7a5e644e711a97efd177");
const mm1 = prefix(".mm1", 783, "6371114109e350eefc5af2c882c542c0067dade61e142282081fed7d8388e8df");
const explicit = original.replace("def ifp (p a b: wff): wff;",
  "def ifp (p a b: wff): wff = $ p /\\ a \\/ ~p /\\ b $;");
assert.equal(sha256(explicit), "58ad36f73bc713325aa5672f5a148df70bf77836c38017c87eb656e9d4b3a68a");
const source = join(work, "prefix.mm1"), spec = join(work, "explicit.mm0"), opaque = join(work, "original.mm0");
const mmb = join(work, "prefix.mmb");
writeFileSync(source, mm1);
writeFileSync(spec, explicit);
writeFileSync(opaque, original);
execFileSync(process.env.MM0RS || "mm0-rs", ["compile", "--strip", "-W", source, mmb]);
assert.equal(sha256(readFileSync(mmb)), "fcc9e16e1e59307349ca28fa733d33ec503dd47af52a622091ee427c454ebabf");
execFileSync(process.env.MM0C || "mm0-c", [mmb], {input: explicit});

const args = (...names) => names.map(name => [name, "W"]);
const prov = f => app("Pr", f);
const im = (a, b) => app("im", a, b);
const not = a => app("not", a);
const both = lam(args("x", "y"), not(im("x", not("y"))));
const either = lam(args("x", "y"), im(not("x"), "y"));
const iff = lam(args("x", "y"), app(both, im("x", "y"), im("y", "x")));
const ifp = lam(args("p", "a", "b"), app(either, app(both, "p", "a"), app(both, not("p"), "b")));
const theory = [["W", u0], ["Pr", arrow("W", u0)], ["im", arrow("W", arrow("W", "W"))], ["not", arrow("W", "W")],
  ["ax_1", pi(args("a", "b"), prov(im("a", im("b", "a"))))],
  ["ax_2", pi(args("a", "b", "c"), prov(im(im("a", im("b", "c")), im(im("a", "b"), im("a", "c")))))],
  ["ax_3", pi(args("a", "b"), prov(im(im(not("a"), not("b")), im("b", "a"))))],
  ["ax_mp", pi(args("a", "b"), arrow(prov(im("a", "b")), arrow(prov("a"), prov("b"))))]];
for (const [theorem, premise, result] of [["ifppos", "p", "a"], ["ifpneg", not("p"), "b"]]) {
  const type = encode(pi([...theory, ...args("p", "a", "b")], prov(im(premise, app(iff, app(ifp, "p", "a", "b"), result)))));
  let first;
  for (const backend of ["wasm", "jvm"]) {
    const out = join(work, theorem + "-" + backend + ".bin");
    execFileSync(process.execPath, [join(compiler, "compile.mjs"), build, spec, mmb, theorem, out, backend, "binding-calls"]);
    const pair = readFileSync(out);
    assert.deepEqual(pair.subarray(-type.length), type, theorem + " public classifier");
    if (first) assert.deepEqual(pair, first);
    first = pair;
    const concrete = join(work, theorem + "-" + backend + "-concrete.bin");
    execFileSync(process.execPath, [join(compiler, "compile.mjs"), build, opaque, mmb, theorem, concrete, backend, "binding-concrete"]);
    assert.deepEqual(readFileSync(concrete), pair, theorem + " concrete interpretation");
  }
  const expected = join(work, theorem + ".type");
  writeFileSync(expected, type);
  execFileSync(process.execPath, [join(compiler, "check-certificate.mjs"), build, join(work, theorem + "-wasm.bin"), expected]);
  console.log(theorem, first.length, "bytes with exact classifier", type.length, "bytes");
}
const check = spawnSync(process.execPath, [join(compiler, "check-certificate.mjs"), build,
  join(work, "ifppos-wasm.bin"), join(work, "ifpneg.type")], {encoding: "utf8"});
if (check.error) throw check.error;
assert.equal(check.status, 1, check.stderr);
assert.match(check.stderr, /classifier differs from the requested classifier/);
const wrong = join(work, "different-equation.mm0");
writeFileSync(wrong, explicit.replace("= $ p /\\ a \\/ ~p /\\ b $;", "= $ a $;"));
for (const backend of ["wasm", "jvm"]) {
  const out = join(work, "ifppos-" + backend + "-concrete.bin"), before = readFileSync(out);
  const result = spawnSync(process.execPath, [join(compiler, "compile.mjs"), build, wrong,
    mmb, "ifppos", out, backend, "binding-concrete"], {encoding: "utf8"});
  if (result.error) throw result.error;
  assert.equal(result.status, 1, result.stderr);
  assert.match(result.stderr, /MM0 rejected the public specification or the proof/);
  assert.deepEqual(readFileSync(out), before);
}
console.log("Publicly interleaved Peano prefix passed both backends. Artifacts:", work);
