import {join} from "node:path";
import {classifierOffset} from "./let-check.mjs";
import {readBounded, releaseLimits, VerificationLimit, verificationLimits, verifyTarget, verifyExplicit} from "./verification.mjs";

try {
  const [build, certificate, classifier, ...extra] = process.argv.slice(2);
  if (!build || !certificate || (classifier !== "--public" && extra.length))
    throw new Error("Usage: node check-certificate.mjs BUILD CERTIFICATE [EXPECTED_CLASSIFIER | --public SPEC.mm0 THEOREM [--interpretation PIN | PROFILE [PIN]]]");
  const resources = releaseLimits(), read = path => readBounded(path, resources.input);
  const pair = readBounded(certificate, resources.output);
  if (pair[0] === 0x45) { // 'E' starts the explicit title line.
    const {layout} = await import("./explicit/xpr.mjs");
    const entries = layout(pair), last = entries.at(-1);
    let expected;
    if (classifier === "--public") {
      const {readPublic} = await import("./explicit/public.mjs");
      const {resolvePublic,symbolicPublic} = await import("./explicit/symbolic-public.mjs");
      const [spec,theorem,selection = "conversion",modelPath] = extra;
      const profile = selection === "--interpretation" ? "conversion" : selection;
      if (selection === "--interpretation" && !modelPath) throw new Error("Missing public interpretation");
      if (!["projection","nonbinding","ground-unary","abstract-chain","tagged-unary","chain-cuts","ground-calls","symbolic","scoped","conversion"].includes(profile) || (profile==="conversion" ? ![2,3,4].includes(extra.length) : extra.length !== (profile === "ground-unary" ? 4 : 3)))
        throw new Error("Expected an MM0 specification, theorem, explicit profile and its public interpretation");
      const model = ["scoped","symbolic","conversion"].includes(profile) ? symbolicPublic(resolvePublic(spec).bytes,theorem,profile!=="symbolic",profile==="conversion") : await readPublic(build,read(spec),Buffer.from(theorem));
      if(profile==="conversion") {
        const {pinConversion}=await import("./explicit/conversion.mjs");
        pinConversion(model,pair,modelPath && read(modelPath),entries);
      } else if (modelPath) {
        const {groundModel} = await import("./explicit/ground.mjs");
        groundModel(model,read(modelPath)).pin(pair);
      } else if (profile === "symbolic" || profile === "scoped") {
        const {pinSymbolic} = await import("./explicit/symbolic.mjs");
        pinSymbolic(model,pair,entries);
      } else if (profile === "ground-calls") {
        const {pinGroundCalls} = await import("./explicit/ground-calls.mjs");
        pinGroundCalls(model,pair,entries);
      } else if (profile === "chain-cuts") {
        const {pinChainCuts} = await import("./explicit/chain-cuts.mjs");
        pinChainCuts(model,pair,entries);
      } else if (profile === "tagged-unary") {
        const {taggedTheory} = await import("./explicit/tagged.mjs");
        taggedTheory(model).read(pair);
      } else {
        const {expectedClassifier} = await import("./explicit/compiler.mjs");
        expected = expectedClassifier(model,profile);
      }
    } else if (classifier) expected = read(classifier);
    if (expected && !pair.subarray(last.classifier,last.end).equals(expected))
      throw new Error("Certificate classifier differs from the requested classifier");
    verifyExplicit(pair);
    console.log(`Verified ${entries.length} explicit entries at a ${last.end-last.classifier}-byte final classifier.`);
  } else {
    if (classifier === "--public") throw new Error("Expected an explicit certificate");
    const at = classifierOffset(pair);
    if (!at || at === pair.length) throw new Error("Certificate must contain a subject followed by its classifier");
    if (classifier && !pair.subarray(at).equals(read(classifier)))
      throw new Error("Certificate classifier differs from the requested classifier");
    verifyTarget(join(build, "checker-bounded.wasm"), pair, verificationLimits(), "split-lets");
    console.log(`Verified ${at}-byte annotated subject at its ${pair.length - at}-byte classifier.`);
  }
} catch (error) {
  console.error(error.message);
  const stackLimit = error instanceof RangeError && /call stack/i.test(error.message);
  process.exitCode = error instanceof VerificationLimit || stackLimit ? 2 : 1;
}
