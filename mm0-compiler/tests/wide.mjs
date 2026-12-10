import assert from "node:assert/strict";
import {execFileSync} from "node:child_process";
import {mkdtempSync, readFileSync, writeFileSync} from "node:fs";
import {join, resolve} from "node:path";
import {app, arrow, encode, lam, pi, u0, u1} from "./target.mjs";

const build = resolve(process.argv[2]), compiler = resolve(process.argv[3]);
const work = mkdtempSync(join(build, "wide-"));
const atoms = Array.from({length: 55}, (_, i) => "_x" + i);
const sorts = "sort obj;\nstrict provable sort wff;\n";
const head = `theorem high {${atoms.join(" ")}: obj} (P: wff _x54)`;
const spec = join(work, "high.mm0"), source = join(work, "high.mm1");
writeFileSync(spec, sorts + `${head}: $ P $ > $ P $;\n`);
writeFileSync(source, sorts + `pub ${head} (h: $ P $): $ P $ = 'h;\n`);

const applied = app("Pr", app("P", "_x54"));
const fields = [["D", u0], ["W", u0], ["Pr", arrow("W", u1)], ["inhabited", "D"],
  ...atoms.map(x => [x, "D"]), ["P", arrow("D", "W")], ["h", applied]];
const expected = Buffer.concat([encode(lam(fields, "h")), encode(pi(fields, applied))]);

for (const indexed of [false, true]) {
  const mmb = join(work, indexed ? "indexed.mmb" : "stripped.mmb");
  execFileSync(process.env.MM0RS || "mm0-rs",
    ["compile", ...(indexed ? [] : ["--strip"]), "-W", source, mmb], {stdio: "inherit"});
  const bytes = readFileSync(mmb);
  assert.equal(bytes.readBigUInt64LE(32) !== 0n, indexed);
  const judgment = bytes.readUInt32LE(20), args = bytes.readUInt32LE(judgment + 4);
  assert.equal(bytes.readBigUInt64LE(args + 8 * 55) & 0x00ffffffffffffffn, 1n << 54n);
  execFileSync(process.env.MM0C || "mm0-c", [mmb], {input: readFileSync(spec)});
  for (const backend of ["wasm", "jvm"]) {
    const out = join(work, backend + ".bin");
    execFileSync(process.execPath, [join(compiler, "compile.mjs"), build, spec, mmb, "high", out, backend, "binding-calls"]);
    assert.deepEqual(readFileSync(out), expected);
  }
}

const extraSorts = Array.from({length: 127}, (_, i) => "s" + i);
const terms = Array.from({length: 260}, (_, i) => "k" + i);
const theory = extraSorts.map(name => `strict sort ${name};\n`).join("") + "strict provable sort wff;\n"
  + terms.map(name => `term ${name}: wff;\n`).join("") + "axiom before: $ k259 $;\n";
const largeSpec = join(work, "tables.mm0"), largeSource = join(work, "tables.mm1"), largeMmb = join(work, "tables.mmb");
writeFileSync(largeSpec, theory + "theorem tables: $ k259 $;\n");
writeFileSync(largeSource, theory + "pub theorem tables: $ k259 $ = 'before;\n");
execFileSync(process.env.MM0RS || "mm0-rs", ["compile", "--strip", "-W", largeSource, largeMmb]);
const tables = readFileSync(largeMmb);
assert.equal(tables[5], 128);
assert.equal(tables.readUInt32LE(8), 260);
const checked = app("Pr", "k259");
const largeFields = [...extraSorts.map(name => [name, u0]), ["W", u0], ["Pr", arrow("W", Buffer.from([0,127,0]))],
  ...terms.map(name => [name, "W"]), ["before", checked]];
const largeExpected = Buffer.concat([encode(lam(largeFields, "before")), encode(pi(largeFields, checked))]);
for (const backend of ["wasm", "jvm"]) {
  const out = join(work, backend + "-tables.bin");
  execFileSync(process.execPath, [join(compiler, "compile.mjs"), build, largeSpec, largeMmb, "tables", out, backend, "binding-calls"]);
  assert.deepEqual(readFileSync(out), largeExpected);
}
console.log("MMB dependency bit 54, both index modes, and wide sort and operator tables passed. Artifacts:", work);
