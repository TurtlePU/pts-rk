import {readFileSync, statSync} from "node:fs";
import {join} from "node:path";
import {classifierOffset} from "./let-check.mjs";
import {certificateLimit, VerificationLimit, verificationLimits, verifyTarget} from "./verification.mjs";

function read(path) {
  const {size} = statSync(path);
  if (!size || size > certificateLimit) throw new Error("Target certificate outside the 1 MiB limit");
  return readFileSync(path);
}

try {
  const [build, certificate, classifier, ...extra] = process.argv.slice(2);
  if (!build || !certificate || extra.length)
    throw new Error("Usage: node check-certificate.mjs BUILD CERTIFICATE [EXPECTED_CLASSIFIER]");
  const pair = read(certificate);
  const at = classifierOffset(pair);
  if (!at || at === pair.length) throw new Error("Certificate must contain a subject followed by its classifier");
  if (classifier && !pair.subarray(at).equals(read(classifier)))
    throw new Error("Certificate classifier differs from the requested classifier");
  verifyTarget(join(build, "checker-bounded.wasm"), pair, verificationLimits(), "split-lets");
  console.log(`Verified ${at}-byte annotated subject at its ${pair.length - at}-byte classifier.`);
} catch (error) {
  console.error(error.message);
  process.exitCode = error instanceof VerificationLimit ? 2 : 1;
}
