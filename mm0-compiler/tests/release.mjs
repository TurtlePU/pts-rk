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
const packaged = name => join(bundle, "mm0-compiler", name);
const build = join(bundle, "build"), spec = join(bundle, "tutorial/id.mm0");
const mmb = join(bundle, "tutorial/id.mmb"), pin = join(bundle, "tutorial/id.pin");
const xpr = read("tutorial/id.xpr"), pair = read("tutorial/certificate.bin");
const mm0c = join(work, "mm0-c");
execFileSync(process.env.CC || "cc", ["-O2", "-std=gnu11", join(bundle, "vendor/mm0-c/main.c"), "-o", mm0c]);
const env = {...process.env, MM0C: mm0c};
delete env.EXPLICIT_CHECKER_JAR;
delete env.MM0_EXPLICIT_BACKEND;
const run = (args, settings = {}) => execFileSync(process.execPath, args, {cwd: work, env: {...env, ...settings}});
const denied = (args, expression) => {
  const result = spawnSync(process.execPath, args, {cwd: work, env, encoding: "utf8"});
  if (result.error) throw result.error;
  assert.equal(result.status, 1, result.stderr);
  assert.match(result.stderr, expression);
};
const verify = packaged("release/verify.mjs"), cli = packaged("compile.mjs");
const check = packaged("check-certificate.mjs"), noProof = {MM0C: join(work, "absent")};
run([verify, bundle], noProof);
run([verify, bundle, "--source"]);
const received = join(work, "received.xpr");
writeFileSync(received, xpr);
for (const backend of ["wasm", "jvm"]) {
  const output = join(work, backend + ".xpr");
  run([cli, build, spec, mmb, "id", output, backend, "--interpretation", pin]);
  assert.deepEqual(readFileSync(output), xpr);
  run([check, build, received, "--public", spec, "id", "--interpretation", pin],
    {...noProof, MM0_EXPLICIT_BACKEND: backend});
  run([cli, build, spec, mmb, "id", output, backend, "binding-calls", "native"]);
  assert.deepEqual(readFileSync(output), pair);
}
const other = join(work, "first.xpr"), fixture = packaged("fixtures/projections");
run([cli, build, fixture + ".mm0", fixture + ".mmb", "first", other]);
run([check, build, other], noProof);
denied([check, build, other, "--public", spec, "id"], /Wrong conversion theorem or profile/);

// Exercise an opaque interpretation and a multi-megabyte proof in the extracted toolchain.
if (process.argv[3]) {
  const upstream = resolve(process.argv[3]);
  const reference = JSON.parse(readFileSync(new URL(
    "../../docs/direct-r-handoff/verification/mm0-compiler/linear-release-8-preflight-2026-12-14.json", import.meta.url)));
  const peano = reference.corpora.peano, name = "ljoinS";
  const row = reference.rows.find(([source, theorem]) => source === "peano" && theorem === name);
  const publicFile = join(upstream, peano.spec), proof = join(work, "peano.mmb"), chosen = join(work, "ljoinS.pin");
  assert.equal(fileRecord(readFileSync(publicFile)).sha256, peano.spec_sha256);
  execFileSync(process.env.MM0RS || "mm0-rs", ["compile", "--strip", "-W", join(upstream, peano.proof_source), proof]);
  assert.equal(fileRecord(readFileSync(proof)).sha256, peano.stripped_mmb.sha256);
  const interpretation = run([packaged("explicit/definition-interpretation.mjs"), publicFile, proof, name]);
  assert.equal(fileRecord(interpretation).sha256, row[7]);
  writeFileSync(chosen, interpretation);
  for (const backend of ["wasm", "jvm"]) {
    const out = join(work, backend + "-ljoinS.xpr");
    run([cli, build, publicFile, proof, name, out, ...(backend === "wasm" ? [] : [backend]), "--interpretation", chosen]);
    assert.deepEqual(fileRecord(readFileSync(out)), {bytes: row[2], sha256: row[5]});
    run([check, build, out, "--public", publicFile, name, "--interpretation", chosen],
      {...noProof, MM0_EXPLICIT_BACKEND: backend});
    denied([check, build, out, "--public", publicFile, name, "--interpretation", pin], /Pinned definition interpretation differs/);
  }
  console.log(`Extracted producer and both stock recipients reproduced ${name} (${row[2]} bytes) with its reviewed interpretation.`);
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
denied([verify, tampered], /Bundled classifier differs from the translation of tutorial id/);
for (const file of ["subject.bin", "classifier.bin", "certificate.bin"]) {
  const path = "tutorial/" + file;
  writeFileSync(join(tampered, path), read(path));
  manifest.files[path] = fileRecord(read(path));
}
const otherBytes = readFileSync(other);
writeFileSync(join(tampered, "tutorial/id.xpr"), otherBytes);
manifest.files["tutorial/id.xpr"] = fileRecord(otherBytes);
writeFileSync(join(tampered, "manifest.json"), JSON.stringify(manifest));
denied([verify, tampered], /Wrong conversion theorem or profile/);
console.log("Extracted XPR7 and native examples reproduced on both backends using the bundled MM0 verifier source.");
console.log("Both valid certificates of a different theorem were rejected after updating their manifest digests.");
console.log("Bundle test artifacts:", work);
