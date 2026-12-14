import assert from "node:assert/strict";
import {execFileSync, spawnSync} from "node:child_process";
import {copyFileSync, linkSync, mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync} from "node:fs";
import {homedir} from "node:os";
import {dirname, join, resolve} from "node:path";
import {fileURLToPath} from "node:url";
import {compileTutorial} from "./compile-tutorial.mjs";
import {bundleName, declaration, inventory, kernelSources, mm0Sources, runtime, sources} from "./manifest.mjs";
import {tutorial} from "./tutorial.mjs";

const [source, output, ...rest] = process.argv.slice(2);
if (!source || !output || rest.length) {
  console.error("Usage: node build.mjs MM0_CHECKOUT OUTPUT_DIRECTORY");
  process.exit(1);
}
const compiler = fileURLToPath(new URL("../", import.meta.url));
const upstream = resolve(source);
const out = resolve(output);

function run(program, args) {
  execFileSync(program, args, {stdio: "inherit"});
}
function version(program, args) {
  const result = spawnSync(program, args, {encoding: "utf8"});
  if (result.error) throw result.error;
  assert.equal(result.status, 0, result.stderr);
  return (result.stdout + result.stderr).trim();
}
const revision = path => version("git", ["-C", path, "rev-parse", "HEAD"]);
const java = process.env.JAVA_HOME ? join(process.env.JAVA_HOME, "bin/java") : "java";
const literate = process.env.LITERATE_KOTLIN_DIR || join(homedir(), "air/Literate_Kotlin");

assert.equal(revision(upstream), tutorial.revision, "MM0 checkout differs from the pinned revision");
const buildTools = {
  node: process.version,
  java: version(java, ["-version"]),
  kotlin: version(process.env.KOTLINC || "kotlinc", ["-version"]),
  wabt: version(process.env.WAT2WASM || "wat2wasm", ["--version"]),
  extractorRevision: revision(literate),
  pythonAndPygments: version("python3", ["-c", "import sys, pygments; print(sys.version.split()[0], pygments.__version__)"]),
  mm0Rs: version(process.env.MM0RS || "mm0-rs", ["--version"]),
};

mkdirSync(out, {recursive: true});
const stage = mkdtempSync(join(out, ".mm0-release-"));
const bundle = join(stage, bundleName);
const build = join(stage, "build");
function copy(from, path) {
  const dest = join(bundle, path);
  mkdirSync(dirname(dest), {recursive: true});
  if (path.endsWith(".jar")) run("python3", [join(compiler, "release/canonical-jar.py"), from, dest]);
  else copyFileSync(from, dest);
}

try {
  run("bash", [join(compiler, "build.sh"), build]);
  copy(join(compiler, "release/BUNDLE.md"), "README.md");
  copy(join(compiler, "../normsubst-typechecker/typechecker.wat"), "normsubst-typechecker/typechecker.wat");
  for (const path of sources) copy(join(compiler, path), "mm0-compiler/" + path);
  for (const path of runtime) copy(join(build, path), "build/" + path);
  for (const path of kernelSources)
    copy(join(compiler, "../explicit", path), "explicit/" + path);
  const kernels = join(stage, "kernels");
  run("bash", [join(compiler, "../explicit/tools/build-kernels.sh"), kernels]);
  for (const unit of ["checker", "elaborator"]) {
    const name = unit + ".wasm";
    assert.deepEqual(readFileSync(join(kernels, name)), readFileSync(join(compiler, "../explicit/bin", name)),
      "Rebuilt stock Wasm differs: " + unit);
    copy(join(kernels, name), "explicit/bin/" + name);
  }
  copy(join(kernels, "kernels.jar"), "explicit/bin/kernels.jar");
  // Select this build for the JVM checks, including when rebuilding an extracted bundle.
  process.env.EXPLICIT_CHECKER_JAR = join(bundle, "explicit/bin/kernels.jar");
  const vendor = join(bundle, "vendor/mm0-c");
  mkdirSync(vendor, {recursive: true});
  for (const name of [...mm0Sources, "LICENSE.txt"]) {
    const path = name === "LICENSE.txt" ? name : "mm0-c/" + name;
    writeFileSync(join(vendor, name), execFileSync("git", ["-C", upstream, "show", tutorial.revision + ":" + path]));
  }
  const example = join(bundle, "tutorial");
  mkdirSync(example);
  compileTutorial(join(bundle, "build"), join(bundle, "mm0-compiler"), upstream, example);
  writeFileSync(join(bundle, "manifest.json"),
    JSON.stringify({...declaration, buildTools, files: inventory(bundle)}, null, 2) + "\n");
  run(process.execPath, [join(bundle, "mm0-compiler/release/verify.mjs"), bundle, "--source"]);
  const name = bundleName + ".tar.gz";
  const archive = join(stage, name);
  run("python3", [join(compiler, "release/archive.py"), bundle, archive]);
  const dest = join(out, name);
  linkSync(archive, dest);
  console.log(dest);
} finally {
  rmSync(stage, {recursive: true, force: true});
}
