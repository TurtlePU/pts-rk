import assert from "node:assert/strict";
import {execFileSync} from "node:child_process";
import {copyFileSync, readFileSync, unlinkSync, writeFileSync} from "node:fs";
import {join} from "node:path";
import {sha256, tutorial, tutorialClassifier} from "./tutorial.mjs";

export function compileTutorial(build, compiler, upstream, work) {
  const spec = readFileSync(join(upstream, tutorial.specFile));
  const classifier = tutorialClassifier(spec);
  const proof = readFileSync(join(upstream, tutorial.proofFile));
  assert.equal(sha256(proof), tutorial.fullProof, "MM1 file differs from the pinned tutorial");
  // The prefix contains every declaration used by id. Later exercises add
  // local definitions and theorems after this public proof.
  const boundary = proof.indexOf("-- Definitions are public by default");
  assert.ok(boundary > 0);
  const prefix = proof.subarray(0, boundary);
  assert.equal(sha256(prefix), tutorial.proofPrefix);
  const mm0 = join(work, "id.mm0"), mm1 = join(work, "id.mm1"), mmb = join(work, "id.mmb");
  writeFileSync(mm0, spec);
  writeFileSync(mm1, prefix);
  execFileSync(process.env.MM0RS || "mm0-rs", ["compile", "--strip", "-W", mm1, mmb], {stdio: "pipe"});
  assert.equal(sha256(readFileSync(mmb)), tutorial.binary, "Stripped tutorial proof differs from the pinned MMB");

  const cli = join(compiler, "compile.mjs");
  const wasm = join(work, "certificate.bin"), jvm = join(work, "jvm.bin");
  for (const [backend, dest] of [["wasm", wasm], ["jvm", jvm]]) {
    execFileSync(process.execPath, [cli, build, mm0, mmb, tutorial.theorem, dest, backend, tutorial.nativeProfile, "native"]);
  }
  const pair = readFileSync(wasm);
  assert.deepEqual(pair, readFileSync(jvm), "JVM and Wasm certificates differ");
  assert.deepEqual(pair.subarray(-classifier.length), classifier);
  assert.equal(sha256(pair), tutorial.certificate, "Tutorial certificate bytes changed");
  unlinkSync(jvm);

  const pin = join(work, "id.pin"), xpr = join(work, "id.xpr");
  const interpretation = execFileSync(process.execPath, [join(compiler, "explicit/definition-interpretation.mjs"),
    mm0, mmb, tutorial.theorem]);
  assert.equal(sha256(interpretation), tutorial.interpretation);
  writeFileSync(pin, interpretation);
  execFileSync(process.execPath, [cli, build, mm0, mmb, tutorial.theorem, xpr]);
  execFileSync(process.execPath, [cli, build, mm0, mmb, tutorial.theorem, jvm, "jvm", "conversion", "explicit", pin]);
  assert.deepEqual(readFileSync(xpr), readFileSync(jvm), "Default and pinned JVM XPR7 outputs differ");
  assert.equal(sha256(readFileSync(xpr)), tutorial.xpr);
  unlinkSync(jvm);

  const subject = pair.subarray(0, -classifier.length);
  writeFileSync(join(work, "subject.bin"), subject);
  writeFileSync(join(work, "classifier.bin"), classifier);
  copyFileSync(join(upstream, "LICENSE.txt"), join(work, "LICENSE.txt"));
  return {pair, classifier};
}
