import {readFileSync} from "node:fs";
import {join} from "node:path";
import {sha256, theoryParameters, tutorial} from "./tutorial.mjs";

const units = ["compiler", "signature", "mmb", "nonbinding-signature", "nonbinding-mmb",
  "nonbinding", "binding-signature", "binding-mmb", "binding"];
export const runtime = [...units.map(unit => unit + ".wasm"), "compiler.jar",
  "checker.wasm", "checker-bounded.wasm", "checker-bounded.wat"];
export const sources = [...units.flatMap(unit => [unit + ".lkt", unit + ".wat"]),
  "Jvm.kt", "build.sh", "compile.mjs", "check-certificate.mjs", "verification.mjs",
  "checker-worker.mjs", "let-check.mjs", "tests/target.mjs",
  "release/archive.py", "release/build.mjs", "release/BUNDLE.md", "release/compile-tutorial.mjs",
  "release/manifest.mjs", "release/tutorial.mjs", "release/verify.mjs"];
export const files = ["README.md", "normsubst-typechecker/typechecker.wat",
  ...runtime.map(file => "build/" + file), ...sources.map(file => "mm0-compiler/" + file),
  ...["id.mm0", "id.mm1", "id.mmb", "subject.bin", "classifier.bin", "certificate.bin", "LICENSE.txt"]
    .map(file => "tutorial/" + file)].sort();

export const declaration = {
  format: 1,
  version: "0.2.0",
  mm0Revision: tutorial.revision,
  mm0Specification: tutorial.specFile,
  mm1Proof: tutorial.proofFile,
  theorem: tutorial.theorem,
  publicOrdinal: tutorial.publicOrdinal,
  profile: tutorial.profile,
  theoryParameters,
  theoremParameters: ["A"],
  encoding: "PTSrk annotated prefix, subject followed by classifier",
};
export const bundleName = "ptsrk-mm0-compiler-" + declaration.version;

export const fixedHashes = {
  "normsubst-typechecker/typechecker.wat": "2f9f8a531223e96a097a76741c198d7948f0ce389b7ec20fa0bb7e6cd251af1f",
  "build/checker.wasm": "0b19b43869c9b05a19ece24aeb709cdc6428989a1f46bcb71dd4c9aee1411b83",
  "build/checker-bounded.wat": "b4c80efc9af1c77ce2d9796b06dc710e26abfd4ff034c43d86ff7d4f6c14f694",
  "build/checker-bounded.wasm": "a5a7e67052315d6e551c31374f1099c8b584d258bc4db0aed902abf6c8cfb183",
  "tutorial/id.mm0": tutorial.spec,
  "tutorial/id.mm1": tutorial.proofPrefix,
  "tutorial/id.mmb": tutorial.binary,
  "tutorial/certificate.bin": tutorial.certificate,
};

export const fileRecord = bytes => ({bytes: bytes.length, sha256: sha256(bytes)});
export function inventory(root) {
  return Object.fromEntries(files.map(path => [path, fileRecord(readFileSync(join(root, path)))]));
}
