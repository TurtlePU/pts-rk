import {readFileSync} from "node:fs";
import {join} from "node:path";
import {sha256, theoryParameters, tutorial} from "./tutorial.mjs";

const units = ["compiler", "signature", "mmb", "nonbinding-signature", "nonbinding-mmb",
  "nonbinding", "binding-signature", "binding-mmb", "binding"];
export const runtime = [...units.map(unit => unit + ".wasm"), "compiler.jar",
  "checker.wasm", "checker-bounded.wasm", "checker-bounded.wat"];
const explicitModules = ["chain", "chain-cuts", "compiler", "conversion", "conversion-replay",
  "conversion-source", "definition-interpretation", "ground", "ground-calls", "nonbinding",
  "public", "scope", "symbolic", "symbolic-public", "tagged", "xpr"];
export const kernelSources = ["FORMAT.md", "checker.lkt", "checker.wat", "elaborator.lkt",
  "elaborator.wat", "tools/build-kernels.sh", "tools/listing_scope.py", "tools/project-jvm.py",
  "tools/Main.kt", "tools/Nat.kt", "tools/run.mjs"];
export const mm0Sources = ["index.c", "main.c", "parser.c", "types.c", "verifier.c",
  "verifier_debug.c", "verifier_types.c"];
export const sources = [...explicitModules.map(unit => "explicit/" + unit + ".mjs"), ...units.flatMap(unit => [unit + ".lkt", unit + ".wat"]),
  "Jvm.kt", "build.sh", "compile.mjs", "check-certificate.mjs", "verification.mjs",
  "checker-worker.mjs", "let-check.mjs", "nat.mjs", "tests/target.mjs",
  "fixtures/projections.mm0", "fixtures/projections.mmb",
  "release/archive.py", "release/canonical-jar.py", "release/build.mjs", "release/BUNDLE.md", "release/compile-tutorial.mjs",
  "release/manifest.mjs", "release/tutorial.mjs", "release/verify.mjs"];
export const files = ["README.md", "normsubst-typechecker/typechecker.wat",
  ...kernelSources.map(file => "explicit/" + file),
  ...["checker.wasm", "elaborator.wasm", "kernels.jar"].map(file => "explicit/bin/" + file),
  ...[...mm0Sources, "LICENSE.txt"].map(file => "vendor/mm0-c/" + file),
  ...runtime.map(file => "build/" + file), ...sources.map(file => "mm0-compiler/" + file),
  ...["id.mm0", "id.mm1", "id.mmb", "id.xpr", "id.pin", "subject.bin", "classifier.bin", "certificate.bin", "LICENSE.txt"]
    .map(file => "tutorial/" + file)].sort();

export const declaration = {
  format: 2,
  version: "0.4.0",
  mm0Revision: tutorial.revision,
  mm0Specification: tutorial.specFile,
  mm1Proof: tutorial.proofFile,
  theorem: tutorial.theorem,
  publicOrdinal: tutorial.publicOrdinal,
  target: "explicit",
  profile: "conversion",
  encoding: "Explicit PTS-rk XPR7",
  certificate: "tutorial/id.xpr",
  interpretation: "tutorial/id.pin",
  native: {profile: tutorial.nativeProfile, certificate: "tutorial/certificate.bin",
    theoryParameters, theoremParameters: ["A"]},
};
export const bundleName = "ptsrk-mm0-compiler-" + declaration.version;

export const fixedHashes = {
  "normsubst-typechecker/typechecker.wat": "c931328d4bb8abb497db6e12a47c314b189b70d077a868b577b3fad9d1f22571",
  "build/checker.wasm": "e946e45444b179d392e1a7e7375fc2090ec898e684a694bc3b382bc4733e504d",
  "build/checker-bounded.wat": "eb99ecf0dc142590b21c23e1a69ad552f96a4033218aa19f2ae5d643883b730d",
  "build/checker-bounded.wasm": "bf1b60eee3891de6917c46dcc5e4bf6d7294638ca5b80a50f1a8e55a90283103",
  "explicit/bin/checker.wasm": "04c7397fd170dee8b3a51bc08d80e2d8734f91ca10f08f079621bc762000a7c7",
  "explicit/bin/elaborator.wasm": "c3e19e2dd245f888c8d48b41651fef698d1daaf073d49235711de87bfb0bdc05",
  "tutorial/id.xpr": tutorial.xpr,
  "tutorial/id.pin": tutorial.interpretation,
  "tutorial/id.mm0": tutorial.spec,
  "tutorial/id.mm1": tutorial.proofPrefix,
  "tutorial/id.mmb": tutorial.binary,
  "tutorial/certificate.bin": tutorial.certificate,
};

export const fileRecord = bytes => ({bytes: bytes.length, sha256: sha256(bytes)});
export function inventory(root) {
  return Object.fromEntries(files.map(path => [path, fileRecord(readFileSync(join(root, path)))]));
}
