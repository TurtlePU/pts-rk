import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { mkdtempSync, readFileSync, writeFileSync } from "node:fs";
import { join, resolve } from "node:path";
import { fileURLToPath } from "node:url";
import { app, arrow, encode, lam, pi, u0, u1 } from "./target.mjs";

const [buildArg, compilerArg] = process.argv.slice(2);
assert.ok(buildArg && compilerArg, "usage: node binding.mjs BUILD_DIR COMPILER_DIR");
const build = resolve(buildArg);
const cli = join(resolve(compilerArg), "compile.mjs");
const work = mkdtempSync(join(build, "binding-"));
const fixtures = fileURLToPath(new URL("./fixtures/", import.meta.url));
const spec = join(fixtures, "binding.mm0");
const mmb = join(work, "binding.mmb");
console.log("M3 fixtures:", work);

function run(program, args, input, env = process.env) {
  const proc = spawnSync(program, args, { input, env, encoding: "utf8", timeout: 30000 });
  if (proc.error) throw proc.error;
  assert.equal(proc.signal, null, `${program} terminated by ${proc.signal}`);
  return proc;
}
function status(proc, expected, label) {
  assert.equal(proc.status, expected, `${label}: ${proc.stderr}\n${proc.stdout}`);
}

status(run(process.execPath, [join(fixtures, "binding-source.mjs"), work]), 0, "source fixtures");

// MM0 also permits a term argument that depends on the surrounding atom x.
// The independent MM0 checker rejects a mismatch with the original statement,
// then accepts the same binary at this new public dependency.
const original = readFileSync(spec, "utf8");
const position = original.indexOf("theorem folded");
const outerSpec = join(work, "outer-dependent.mm0");
const outerBody = original.slice(position).replace("(Q: wff)", "(Q: wff x)");
assert.notEqual(outerBody, original.slice(position));
writeFileSync(outerSpec, original.slice(0, position) + outerBody);
const outerMmb = join(work, "forbidden-x.mmb");
status(run(process.env.MM0C || "mm0-c", [outerMmb], readFileSync(outerSpec)), 0,
  "surrounding dependence preserved by the term application");

const literal = [
  ["D", u0], ["W", u0], ["Pr", arrow("W", u1)],
  ["all", arrow(arrow("D", "W"), "W")], ["atom", arrow("D", "W")],
  ["conj", arrow("W", arrow("W", "W"))],
  ["outer", "D"], ["inner", "D"], ["P", arrow("D", "W")],
];
const all = (x, body) => app("all", lam([[x, "D"]], body));
const formula = (p, q, d) => app("conj", p, app("conj", q, app("atom", d)));
const def = lam([["a", "D"], ["r", arrow("D", "W")], ["q", "W"]],
  all("d", formula(app("r", "a"), "q", "d")));

function target(outerDependent) {
  const fields = [...literal, ["Q", outerDependent ? arrow("D", "W") : "W"]];
  const q = outerDependent ? app("Q", "x") : "Q";
  const expanded = app("Pr", all("x", all("d", formula(app("P", "x"), q, "d"))));
  const folded = app("Pr", all("x", app(def, "x", lam([["v", "D"]], app("P", "v")), q)));
  const captured = app("Pr", all("x", all("d", formula(app("P", "d"), q, "d"))));
  const telescope = [...fields, ["h", expanded]];
  return {
    term: encode(lam(telescope, "h")),
    folded: encode(pi(telescope, folded)),
    expanded: encode(pi(telescope, expanded)),
    captured: encode(pi(telescope, captured)),
    capturedIdentity: encode(lam([...fields, ["h", captured]], "h")),
    capturedIdentityType: encode(pi([...fields, ["h", captured]], captured)),
  };
}

const stock = await WebAssembly.compile(readFileSync(join(build, "checker.wasm")));
async function check(term, type, expected) {
  const { exports: checker } = await WebAssembly.instantiate(stock);
  const bytes = Buffer.concat([term, type]);
  const address = checker.prepare(bytes.length);
  assert.notEqual(address, 0);
  new Uint8Array(checker.memory.buffer, address, bytes.length).set(bytes);
  assert.equal(checker.check(), expected);
}

const standard = target(false), liveOuter = target(true);
for (const expected of [standard, liveOuter]) {
  await check(expected.term, expected.folded, 1);
  await check(expected.term, expected.expanded, 1);
  await check(expected.term, expected.captured, 0);
  await check(expected.capturedIdentity, expected.capturedIdentityType, 1);
}

const approved = [
  ["folded", spec, mmb, standard],
  ["alpha", join(work, "alpha.mm0"), join(work, "alpha.mmb"), standard],
  ["outer", outerSpec, outerMmb, liveOuter],
];
const refused = [
  [join(work, "capture.mm0"), join(work, "capture.mmb")],
  [spec, outerMmb],
  [join(work, "omitted.mm0"), mmb],
];
const ignoresSpec = join(work, "ignores-spec");
writeFileSync(ignoresSpec, "#!/bin/sh\nexit 0\n", {mode: 0o700});

for (const backend of ["jvm", "wasm"]) {
  const invoke = (s, b, out, env) =>
    run(process.execPath, [cli, build, s, b, "folded", out, backend, "binding"], undefined, env);
  for (const [label, s, b, expected] of approved) {
    const out = join(work, `${label}-${backend}.bin`);
    status(invoke(s, b, out), 0, label + "/" + backend);
    assert.deepEqual(readFileSync(out), Buffer.concat([expected.term, expected.folded]), label + "/" + backend);
  }
  const out = join(work, `folded-${backend}.bin`);
  const originalPair = readFileSync(out);
  for (const [s, b] of refused) {
    assert.notEqual(invoke(s, b, out).status, 0, s + "/" + backend);
    assert.deepEqual(readFileSync(out), originalPair);
  }
  const noParser = invoke(spec, mmb, out, {...process.env, MM0C: ignoresSpec});
  assert.notEqual(noParser.status, 0);
  assert.match(noParser.stderr, /specification parsing enabled/);
  assert.deepEqual(readFileSync(out), originalPair);
}
writeFileSync(join(work, "folded-expanded.bin"), Buffer.concat([standard.term, standard.expanded]));
console.log("Binding certificates agree for alpha-renaming and live outer dependence. Both reject capture and unauthenticated public statements.");
