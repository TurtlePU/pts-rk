import assert from "node:assert/strict";
import {readFileSync} from "node:fs";
import {join, resolve} from "node:path";
import {VerificationLimit, verifyExplicit, verifySource, verifyTarget} from "../verification.mjs";
import {symbolicPublic} from "../explicit/symbolic-public.mjs";
import {pinConversion} from "../explicit/conversion.mjs";
import {declaration, fixedHashes, inventory} from "./manifest.mjs";
import {sha256, tutorialClassifier} from "./tutorial.mjs";

try {
  const [directory, flag, ...rest] = process.argv.slice(2);
  if (!directory || (flag && flag !== "--source") || rest.length)
    throw new Error("Usage: node verify.mjs BUNDLE_DIRECTORY [--source]");
  const root = resolve(directory);
  const read = path => readFileSync(join(root, path));
  const {files, buildTools, ...claim} = JSON.parse(read("manifest.json"));
  assert.deepEqual(claim, declaration, "Manifest describes a different theorem or interpretation");
  assert.ok(buildTools && typeof buildTools === "object", "Manifest lacks build tool provenance");
  const actual = inventory(root);
  assert.deepEqual(actual, files, "Manifest inventory does not match bundle files");

  const spec = read("tutorial/id.mm0");
  const classifier = read("tutorial/classifier.bin");
  const subject = read("tutorial/subject.bin");
  const pair = read("tutorial/certificate.bin");
  assert.deepEqual(classifier, tutorialClassifier(spec),
    "Bundled classifier differs from the translation of tutorial id");
  assert.deepEqual(pair, Buffer.concat([subject, classifier]), "Certificate is not subject followed by classifier");
  const xpr = read(declaration.certificate);
  const publicModel = symbolicPublic(spec, declaration.theorem, true, true);
  pinConversion(publicModel, xpr, read(declaration.interpretation));
  for (const [file, digest] of Object.entries(fixedHashes))
    assert.equal(actual[file].sha256, digest, `Unexpected pinned artifact ${file}`);
  verifyExplicit(xpr);
  verifyTarget(join(root, "build/checker-bounded.wasm"), pair);
  if (flag === "--source") verifySource(spec, read("tutorial/id.mmb"), true);
  console.log(`Verified MM0 tutorial id from the public statement and interpretation: ${xpr.length} XPR7 bytes.`);
  console.log(`Verified the native subject and classifier (${subject.length} + ${classifier.length} bytes).`);
  console.log(`XPR7 SHA-256 ${sha256(xpr)}`);
  if (flag === "--source") console.log("The MM0 verifier also accepted the pinned specification and proof.");
} catch (error) {
  console.error(error.message);
  process.exitCode = error instanceof VerificationLimit ? 2 : 1;
}
