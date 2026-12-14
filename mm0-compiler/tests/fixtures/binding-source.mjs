// Build the stripped upstream fixture and its source-checker controls.
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { createHash } from "node:crypto";
import { mkdirSync, readFileSync, writeFileSync } from "node:fs";
import { join, resolve } from "node:path";
import { fileURLToPath } from "node:url";

const output = process.argv[2];
assert.ok(output, "usage: node binding-source.mjs OUTPUT_DIR");
const work = resolve(output);
mkdirSync(work, { recursive: true });
const fixtures = fileURLToPath(new URL(".", import.meta.url));
const file = name => join(work, name);
function run(bin, args, expected, input) {
  const proc = spawnSync(bin, args, { input, encoding: "utf8", timeout: 30000 });
  if (proc.error) throw proc.error;
  const report = proc.stdout + proc.stderr;
  assert.equal(proc.status, expected, report);
  return report;
}
function compile(mm1, mmb) {
  run(process.env.MM0RS || "mm0-rs", ["compile", "--strip", "-W", mm1, mmb], 0);
}
function verify(mmb, mm0, code) {
  return run(process.env.MM0C || "mm0-c", [mmb], code, readFileSync(mm0));
}
const spec = join(fixtures, "binding.mm0");
const mmb = file("binding.mmb");
compile(join(fixtures, "binding.mm1"), mmb);
verify(mmb, spec, 0);
const bytes = readFileSync(mmb);
assert.equal(createHash("sha256").update(bytes).digest("hex"),
  "3064df4f3f118ca4c1da4768a5294b8477de5206f261b4be6a34228766102ddf");
// The last URef in the definition reads the very dummy introduced by UDummy.
assert.equal(bytes.subarray(0xb0, 0xbf).toString("hex"), "303370027201700272027001720300");
assert.equal(bytes.subarray(0x13e, 0x146).toString("hex"), "171a1852071b1800");

for (const ext of ["mm0", "mm1"]) {
  const text = readFileSync(join(fixtures, "binding." + ext), "utf8");
  const at = text.indexOf("theorem folded");
  assert.ok(at >= 0);
  const rename = (s, names) => s.replace(/[a-zA-Z_]+/g, id => names[id] ?? id);
  const prefix = rename(text.slice(0, at), { _x: "_v", d: "fresh", x: "i", P: "S", Q: "T", t: "u" });
  const theorem = rename(text.slice(at), { x: "outer", d: "inner", P: "Open", Q: "Closed", h: "evidence" });
  writeFileSync(file("alpha." + ext), prefix + theorem);
}
compile(file("alpha.mm1"), file("alpha.mmb"));
verify(file("alpha.mmb"), file("alpha.mm0"), 0);
assert.deepEqual(readFileSync(file("alpha.mmb")), bytes);

// Bit 0 permits x, bit 1 permits d. Keep the public spec aligned for the
// capture control, so the failing test is freshness while unfolding.
assert.equal(bytes[0xe0], 0);
const capture = Buffer.from(bytes);
capture[0xe0] = 2;
writeFileSync(file("capture.mmb"), capture);
const text = readFileSync(spec, "utf8");
// The reference checker also permits an opaque declaration of this binary
// definition. The binding compiler must refuse that weaker public statement.
const omitted = text.replace(/^(def wrap [^=\n]+?) = \$[^$]*\$;$/m, "$1;");
assert.notEqual(omitted, text);
writeFileSync(file("omitted.mm0"), omitted);
verify(mmb, file("omitted.mm0"), 0);

const at = text.indexOf("theorem folded");
const allowedD = text.slice(0, at) + text.slice(at).replace("(Q: wff)", "(Q: wff d)");
assert.notEqual(allowedD, text);
writeFileSync(file("capture.mm0"), allowedD);
assert.match(verify(file("capture.mmb"), file("capture.mm0"), 255), /dummy disjoint variable violation/);

const allowedX = Buffer.from(bytes);
allowedX[0xe0] = 1;
writeFileSync(file("forbidden-x.mmb"), allowedX);
assert.match(verify(file("forbidden-x.mmb"), spec, 255), /variable type does not match theorem/);
console.log("Binder source and alpha variant accepted; captured dummy and changed public mask rejected.");
