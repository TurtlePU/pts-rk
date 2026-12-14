import assert from "node:assert/strict";
import {execFileSync, spawnSync} from "node:child_process";
import {createHash} from "node:crypto";
import {readFileSync, writeFileSync, mkdirSync} from "node:fs";
import {delimiter, join} from "node:path";
import {app, encode, lam, pi, u0, u1} from "../target.mjs";
import {verifySource} from "../../verification.mjs";

const [build, out] = process.argv.slice(2);
const original = readFileSync(new URL("../../rocq/theories/CombinatoryLogic-rk/CombinatoryPTS-rk.mm0", import.meta.url));
assert.equal(createHash("sha256").update(original).digest("hex"),
             "07e6954ee3f8f046ed12ee05f64a276e6e5c9e488678e791b05e2943a5a95e0b");
const rules = Array.from(original.toString().matchAll(/^axiom (\w+)/gm), m => m[1]);
assert.equal(rules.length, 55);
const ruleFile = join(out, "rules.txt");
writeFileSync(ruleFile, rules.join("\n") + "\n");
const producer = join(out, "produce");
const java = process.env.JAVA_HOME ? join(process.env.JAVA_HOME, "bin/java") : "java";
const cp = [join(out, "readback.jar"), join(build, "compiler.jar")].join(delimiter);
async function wasm(name) {
  return (await WebAssembly.instantiate(readFileSync(join(build, name + ".wasm")))).instance.exports;
}
const intake = await wasm("binding-mmb"), selector = await wasm("binding-signature");
const checker = await wasm("checker");

function nativeCheck(pair) {
  const start = checker.prepare(pair.length);
  new Uint8Array(checker.memory.buffer, start, pair.length).set(pair);
  return checker.check();
}

function assemble(name, input, mode) {
  const dir = join(out, name);
  mkdirSync(dir);
  writeFileSync(join(dir, "original.bin"), input);
  const lines = execFileSync(producer, [ruleFile, mode], {input, encoding:"utf8"}).trim().split("\n");
  assert.equal(lines.length, 2);
  const [claim, proof] = lines;
  const header = "theorem probe: $ " + claim + " $";
  const spec = Buffer.concat([original, Buffer.from("\n" + header + ";\n")]);
  writeFileSync(join(dir, "base.mm0"), original);
  writeFileSync(join(dir, "probe.mm0"), spec);
  writeFileSync(join(dir, "probe.mm1"), 'import "base.mm0";\npub ' + header + " = '" + proof + ";\n");
  execFileSync(process.env.MM0RS || "mm0-rs", ["compile", "--strip", "-W", "probe.mm1", "probe.mmb"],
               {cwd:dir, stdio:["ignore","pipe","pipe"]});
  const binary = readFileSync(join(dir, "probe.mmb"));
  return {dir, spec, binary, claim, proof};
}

// Only the checked public statement, selector and its MMB are supplied here.
function readback({dir, spec, binary}) {
  verifySource(spec, binary, true);
  const name = Buffer.from("probe");
  new Uint8Array(selector.memory.buffer).set(Buffer.concat([spec, name]));
  const ordinal = selector.read(spec.length, name.length);
  assert.equal(ordinal, 55);
  new Uint8Array(intake.memory.buffer).set(binary);
  const n = intake.readCalls(binary.length, ordinal);
  assert.ok(n > 0);
  const normalized = join(dir, "wasm.words");
  writeFileSync(normalized, Buffer.from(intake.memory.buffer, 1048576, n));
  // The shim also runs the JVM binary reader and compares every normalized word.
  return execFileSync(java, ["-cp", cp, "ptsrk.mmzero.compiler.ReadbackKt", join(dir,"probe.mm0"),
                              join(dir,"probe.mmb"), normalized, join(dir,"trace.tsv")]);
}

const identity = level => lam([["A",level],["x","A"]],"x");
const identityType = level => pi([["A",level],["x","A"]],"A");
const endo = domain => pi([["x",domain]],domain);
const I = identity(u0), IU = app(I,u0), redex = app(IU,u0);
const cases = [
  ["identity0", I, identityType(u0)],
  ["identity1", identity(u1), identityType(u1)],
  ["apply", IU, endo(u0)],
  ["redexDomain", app(I, redex), endo(redex)],
  ["specialize", lam([["x",redex]],"x"), endo(redex)]
];
const accepted = new Map();
for (const [name, subject, classifier] of cases) {
  const pair = Buffer.concat([encode(subject), encode(classifier)]);
  assert.equal(nativeCheck(pair), 1);
  const pkg = assemble(name, pair, "typed");
  const recovered = readback(pkg);
  assert.deepEqual(recovered, pair);
  assert.equal(nativeCheck(recovered), 1);
  writeFileSync(join(pkg.dir, "readback.bin"), recovered);
  accepted.set(name, pkg);
  console.log(`${name}: mm0-c and stock checker accepted; exact ${encode(subject).length}+${encode(classifier).length} bytes.`);
}

// Two β-equivalent classifiers both check, but only one belongs to this file.
const exact = accepted.get("redexDomain"), other = accepted.get("apply");
assert.equal(nativeCheck(Buffer.concat([encode(app(I,redex)), encode(endo(u0))])), 1);
assert.notDeepEqual(encode(endo(u0)), encode(endo(redex)));
assert.throws(() => verifySource(other.spec, exact.binary, true), /MM0 rejected/);
const reducedClaim = exact.claim.replace(/ \(pi .*$/, other.claim.slice(other.claim.indexOf(" (pi ")));
assert.notEqual(reducedClaim, exact.claim);
assert.throws(() => verifySource(Buffer.from(exact.spec.toString().replace(exact.claim, reducedClaim)),
                                 exact.binary, true), /MM0 rejected/);
assert.match(accepted.get("specialize").proof, /\(! h_subject /);
assert.match(accepted.get("specialize").proof, /\(! rb /);
assert.match(accepted.get("specialize").proof, /\(! sl /);

// The raw substitution graph is defined on syntax in context as well. A
// replacement mentioning y crosses a new binder, changing its index 1 to 2.
const before = encode(lam([["z","hole"]],app("hole","z")), ["y","x","hole"]);
const replacement = encode("y", ["y","x"]);
const openCut = assemble("crossing", Buffer.concat([replacement,before]), "cut");
verifySource(openCut.spec, openCut.binary, true);
assert.match(openCut.proof, /\(! lvhi /);
assert.match(openCut.proof, /\(! svlo /);
const output = "(lam (v (s z)) (app (v (s (s z))) (v z)))";
assert.ok(openCut.claim.endsWith(" " + output));
assert.throws(() => verifySource(Buffer.from(openCut.spec.toString().replace(
    " " + output + " $;", " " + output.replace("(s (s z))","(s z)") + " $;")), openCut.binary, true), /MM0 rejected/);
const invalid = spawnSync(producer, [ruleFile,"typed"], {input:Buffer.concat([replacement,encode(u0)])});
assert.ok(invalid.status > 0);
console.log("Open substitution checked; captured occurrence, mismatched proofs, β-equivalent replacement classifier and free native input rejected.");
