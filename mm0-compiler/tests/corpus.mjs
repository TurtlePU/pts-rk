import assert from "node:assert/strict";
import {execFileSync, spawnSync} from "node:child_process";
import {mkdtempSync, readFileSync, writeFileSync} from "node:fs";
import {join, resolve} from "node:path";
import {sha256} from "../release/tutorial.mjs";

const [buildArg, compilerArg, upstream] = process.argv.slice(2);
assert.ok(buildArg && compilerArg && upstream, "usage: node corpus.mjs BUILD_DIR COMPILER_DIR MM0_SOURCE");
const build = resolve(buildArg), compiler = resolve(compilerArg);
const work = mkdtempSync(join(build, "corpus-"));
const programs = [
  ["hol", "b121aac4e8cae57670e54bbacc3cf826f740abf2643565c0dc9b876618af4602", [
    ["lamTR", "e9d2717f23cabd7d88bb6fe7c9348aab53849ece9c492ec68d1abc1b42f3005f"],
    ["TT", "b379c57572483fd4bdaea3ed7b442b83328842934cf0732781f8e54d0979385d"],
    ["IMP_TRANS", "32870d87893b157257a896345ae3191ba7bf08c4fcc075de8176b40081d46dd6"],
  ]],
  ["peano", "737f6f8fb28441da73f4df03733cc244cbb23de7e059e82ed3c9f92875541813", [
    ["ifppos", "e80d63cc283b0283f6b8e8fd2e22870e8c34bbb211db58c97c16529cc017e719"],
    ["ifpneg", "7b96fac40e6dba82a682b7e857d37495251b07a9b11a4c1129417ad690d733a6"],
    ["divmod", "3b7ad9b6290a443fb9d2a8d9ad72cda34f8afeddab98edb6f3425b4fc863a3bb"],
  ]],
];
for (const [program, binary, theorems] of programs) {
  const source = join(resolve(upstream), "examples", program);
  const spec = source + ".mm0", mmb = join(work, program + ".mmb");
  execFileSync(process.env.MM0RS || "mm0-rs", ["compile", "--strip", "-W", source + ".mm1", mmb]);
  assert.equal(sha256(readFileSync(mmb)), binary);
  execFileSync(process.env.MM0C || "mm0-c", [mmb], {input: readFileSync(spec)});
  for (const [name, digest] of theorems)
    for (const backend of ["wasm", "jvm"]) {
      const out = join(work, program + "-" + name + "-" + backend + ".bin");
      execFileSync(process.execPath, [join(compiler, "compile.mjs"), build, spec, mmb, name, out, backend, "binding-concrete"]);
      assert.equal(sha256(readFileSync(out)), digest, program + "/" + name);
    }
  if (program === "peano")
    for (const backend of ["wasm", "jvm"]) {
      const out = join(work, "budget-" + backend + ".bin");
      writeFileSync(out, "preserve");
      const result = spawnSync(process.execPath,
        [join(compiler, "compile.mjs"), build, spec, mmb, "rec0", out, backend, "binding-concrete"], {encoding: "utf8"});
      if (result.error) throw result.error;
      assert.equal(result.status, 2, result.stderr);
      assert.match(result.stderr, /PTS-rk certificate exceeds the 1 MiB output limit/);
      assert.equal(readFileSync(out, "utf8"), "preserve");
    }
}
const dummy = readFileSync(join(resolve(upstream), "tests/mmb/pass/max_bound_vars.mm0"), "utf8");
assert.equal(sha256(dummy), "084d586cc8255f7f9886e903600986f4a77a6376e9611058bada4d0fe5676b62");
const source = join(work, "many.mm1"), spec = join(work, "many.mm0"), mmb = join(work, "many.mmb");
writeFileSync(source, dummy + "\npub theorem many: $ pred choose $ = 'seed;\n");
writeFileSync(spec, dummy + "\ntheorem many: $ pred choose $;\n");
execFileSync(process.env.MM0RS || "mm0-rs", ["compile", "--strip", "-W", source, mmb]);
for (const backend of ["wasm", "jvm"]) {
  const out = join(work, "many-" + backend + ".bin");
  execFileSync(process.execPath, [join(compiler, "compile.mjs"), build, spec, mmb, "many", out, backend, "binding-calls"]);
  assert.equal(sha256(readFileSync(out)), "44ecea1589b95b926c3c1d3c5ce7e58a758aadc21687ca5a350f30807ea3e56b");
}
console.log("Full pinned HOL and Peano inputs passed for six named theorems on both backends. Artifacts:", work);
