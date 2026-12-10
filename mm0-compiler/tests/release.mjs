import assert from "node:assert/strict";
import {execFileSync, spawnSync} from "node:child_process";
import {cpSync, mkdtempSync, readFileSync, writeFileSync} from "node:fs";
import {tmpdir} from "node:os";
import {join, resolve} from "node:path";
import {fileRecord} from "../release/manifest.mjs";
import {encode, lam, pi, u0} from "./target.mjs";

const bundle = resolve(process.argv[2]);
const work = mkdtempSync(join(tmpdir(), "mm0-release-test-"));
const read = file => readFileSync(join(bundle, file));
const run = args => execFileSync(process.execPath, args, {cwd: work, stdio: "inherit"});
const packaged = name => join(bundle, "mm0-compiler", name);
const pair = read("tutorial/certificate.bin");
run([packaged("release/verify.mjs"), bundle]);
run([packaged("release/verify.mjs"), bundle, "--source"]);
for (const backend of ["wasm", "jvm"]) {
  const output = join(work, backend + ".bin");
  run([packaged("compile.mjs"), join(bundle, "build"), join(bundle, "tutorial/id.mm0"),
    join(bundle, "tutorial/id.mmb"), "id", output, backend, "binding-calls"]);
  assert.deepEqual(readFileSync(output), pair);
}

const {instance: {exports: stock}} = await WebAssembly.instantiate(read("build/checker.wasm"));
function accepts(cert) {
  const pointer = stock.prepare(cert.length);
  new Uint8Array(stock.memory.buffer, pointer, cert.length).set(cert);
  return stock.check() === 1;
}
assert.ok(accepts(pair));

// Give the altered bundle a correct digest table and a genuinely valid
// certificate of another theorem. The requested tutorial type must still win.
const tampered = join(work, "tampered");
cpSync(bundle, tampered, {recursive: true});
const manifest = JSON.parse(read("manifest.json"));
const telescope = [["A", u0], ["a", "A"]];
const subject = encode(lam(telescope, "a"));
const classifier = encode(pi(telescope, "A"));
const wrongClaim = Buffer.concat([subject, classifier]);
assert.ok(accepts(wrongClaim));
for (const [file, bytes] of [["subject.bin", subject], ["classifier.bin", classifier], ["certificate.bin", wrongClaim]]) {
  const path = "tutorial/" + file;
  writeFileSync(join(tampered, path), bytes);
  manifest.files[path] = fileRecord(bytes);
}
writeFileSync(join(tampered, "manifest.json"), JSON.stringify(manifest));
const result = spawnSync(process.execPath, [packaged("release/verify.mjs"), tampered], {cwd: work, encoding: "utf8"});
if (result.error) throw result.error;
assert.equal(result.status, 1, result.stderr);
assert.match(result.stderr, /Bundled classifier differs from the translation of tutorial id/);
console.log("Extracted bundle passed both compiler replays, the stock checker and the wrong-claim control.");
console.log("Bundle test artifacts:", work);
