import assert from "node:assert/strict";
import {execFileSync} from "node:child_process";
import {mkdtempSync, readFileSync} from "node:fs";
import {join, resolve} from "node:path";
import {compileTutorial} from "../release/compile-tutorial.mjs";
import {sha256, tutorial} from "../release/tutorial.mjs";

const [build, compiler, upstream] = process.argv.slice(2);
assert.ok(build && compiler && upstream, "usage: node tutorial.mjs BUILD_DIR COMPILER_DIR MM0_SOURCE");
const work = mkdtempSync(join(resolve(build), "tutorial-"));
const {pair, classifier} = compileTutorial(resolve(build), resolve(compiler), resolve(upstream), work);
console.log("Pinned MM0 tutorial id:", pair.length, "certificate bytes,", classifier.length,
  "classifier bytes, certificate SHA256", sha256(pair));

const full = join(work, "full.mmb");
execFileSync(process.env.MM0RS || "mm0-rs",
  ["compile", "--strip", "-W", join(resolve(upstream), tutorial.proofFile), full]);
for (const backend of ["wasm", "jvm"]) {
  const out = join(work, "full-" + backend + ".bin");
  execFileSync(process.execPath, [join(resolve(compiler), "compile.mjs"), resolve(build),
    join(work, "id.mm0"), full, tutorial.theorem, out, backend, tutorial.nativeProfile, "native"]);
  assert.deepEqual(readFileSync(out), pair, "full tutorial must emit the same certificate");
}
console.log("The full pinned MM0 file yields the same id certificate on both backends.");
console.log("Tutorial artifacts:", work);
