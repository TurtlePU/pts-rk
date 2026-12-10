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
    ["lamTR", "fdff0e36535c5872f5fdfff11d1522be1877286d59bfb0b99134e8b646962e30"],
    ["TT", "b2233172cece74e96015add303154ab53a633a60a9ce8778fee60662f24e552d"],
    ["IMP_TRANS", "d67ca6229fa8022b576d73f6ae499eb367333897770dfef4c521d441a108ead7"],
  ]],
  ["peano", "737f6f8fb28441da73f4df03733cc244cbb23de7e059e82ed3c9f92875541813", [
    ["ifppos", "399d910684d6f237f12df70cacb02288fa5ce04079e59898200d1a9986fb6681"],
    ["ifpneg", "d9697bdbd71b073652cf78b1687353a622c944347b173cb71c71453b73034c80"],
    ["divmod", "890497850287cdc89b496e8b15df46938cf86684038aca3dce76cc0a24dd2276"],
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
  assert.equal(sha256(readFileSync(out)), "8329e53994f1740e97f5f7fd38a5fc0e481a3ca084078fe4aaeefcc58df6bb47");
}
console.log("Full pinned HOL and Peano inputs passed for six named theorems on both backends. Artifacts:", work);
