// Qualify the public compiler and recipient against the previously recorded files.
import assert from "node:assert/strict";
import {spawnSync} from "node:child_process";
import {existsSync, mkdtempSync, readFileSync, writeFileSync} from "node:fs";
import {join, resolve} from "node:path";
import {fileURLToPath} from "node:url";
import {sourceRows} from "../explicit/conversion-source.mjs";
import {layout} from "../explicit/xpr.mjs";
import {sha256, tutorial} from "../release/tutorial.mjs";
import {replaceLast} from "./mmb-program.mjs";

const [buildArg, sourceArg = process.env.MM0_SOURCE, ...extra] = process.argv.slice(2);
assert.ok(buildArg && sourceArg && !extra.length, "Usage: node explicit-corpus.mjs BUILD MM0_SOURCE");
const build = resolve(buildArg), upstream = resolve(sourceArg);
const compiler = fileURLToPath(new URL("../", import.meta.url));
const jar = process.env.EXPLICIT_CHECKER_JAR ?? join(compiler, "../explicit/_build/kernels/kernels.jar");
assert.ok(existsSync(jar), "Build the JVM kernel with bash explicit/tools/build-kernels.sh or set EXPLICIT_CHECKER_JAR");
const work = mkdtempSync(join(build, "explicit-corpus-"));
console.log("Explicit corpus artifacts:", work);
const backends = ["wasm", "jvm"];
const reference = "linear-release-8-preflight-2026-12-14.json";
const golden = JSON.parse(readFileSync(join(compiler, "../docs/direct-r-handoff/verification/mm0-compiler", reference)));
assert.equal(golden.mm0_revision, tutorial.revision);
const report = {mm0_revision: tutorial.revision, reference, backends, corpora: {}};
const defaults = {...process.env};
for (const key of ["MM0_MAX_INPUT_BYTES", "MM0_MAX_OUTPUT_BYTES", "MM0_MAX_PARSE_DEPTH",
  "MM0_VERIFY_TIMEOUT_MS", "PTSRK_CHECK_MEMORY_MIB"]) delete defaults[key];

function run(program, args, {status = 0, input, env, diagnostic} = {}) {
  const result = spawnSync(program, args, {input, env: {...defaults, ...env}, timeout: 60000});
  if (result.error) throw result.error;
  const stderr = result.stderr.toString();
  assert.equal(result.status, status, [program, ...args, stderr].join(" "));
  if (diagnostic) assert.match(stderr, diagnostic);
  return result.stdout;
}
function compile(spec, mmb, name, out, backend, pin, options) {
  return run(process.execPath, [join(compiler, "compile.mjs"), build, spec, mmb, name, out,
    backend, ...(pin ? ["--interpretation", pin] : [])], options);
}
function check(out, backend, publicArgs = [], options = {}) {
  return run(process.execPath, [join(compiler, "check-certificate.mjs"), build, out, ...publicArgs],
    {...options, env: {...options.env, MM0_EXPLICIT_BACKEND: backend}}).toString().trim();
}
function authenticate(mmb, spec, options) {
  return run(process.env.MM0C || "mm0-c", [mmb], {input: readFileSync(spec), ...options});
}
function write(name, bytes) {
  const path = join(work, name);
  writeFileSync(path, bytes);
  return path;
}

// Keep the stock typing and public obligations independently observable. Each
// altered field below still encodes a well-typed universe in the stock format.
function rejectionControls() {
  const spec = join(compiler, "fixtures/projections.mm0"), mmb = join(compiler, "fixtures/projections.mmb");
  const source = readFileSync(mmb);
  const proof = [[18,0], [22,0], [18,1], [22,0], [18,1]]; // two hypotheses, followed by Q
  const cut = [...proof, [18,3], [23,0], [28,0]]; // convert the second hypothesis, then ConvCut
  const valid = write("conversion.mmb", replaceLast(source, [...cut, [24,0], [30,0]]));
  const pending = write("pending.mmb", replaceLast(source, [...cut, [25,0], [30,0]])); // Sym, ConvSave
  const sorry = write("sorry.mmb", replaceLast(source, [...proof, [32,0]]));
  authenticate(valid, spec);
  authenticate(sorry, spec, {status: 3, diagnostic: /uses sorry/i});
  authenticate(pending, spec, {status: 255, diagnostic: /ConvSave/});

  const original = join(work, "projection.xpr"), converted = join(work, "conversion.xpr");
  compile(spec, mmb, "first", original, "wasm");
  compile(spec, valid, "second", converted, "wasm");
  const before = readFileSync(original), validCut = readFileSync(converted);
  const frames = layout(validCut);
  const refl = frames.filter(e => validCut.subarray(e.start,e.end).equals(Buffer.from([0,24,8,0,0])));
  assert.equal(refl.length, 1);
  function altered(name, bytes, offset, old, value) {
    const changed = Buffer.from(bytes);
    assert.equal(changed[offset], old);
    changed[offset] = value;
    return write(name, changed);
  }
  const forgeries = [
    [altered("sort.xpr", before, layout(before)[3].start+1, 6, 4), "first", /public sort flags/],
    [altered("pending.xpr", validCut, refl[0].start+1, 24, 25), "second", /completed conversion cut/],
    [altered("sorry.xpr", validCut, refl[0].start+1, 24, 32), "second", /proof instruction 32/],
  ];
  const claim = name => ["--public", spec, name];
  for (const backend of backends) {
    check(original, backend, claim("first"));
    check(converted, backend, claim("second"));
    check(original, backend, claim("second"), {status: 1, diagnostic: /Wrong conversion theorem/});
    for (const [file, name, diagnostic] of forgeries) {
      check(file, backend);
      check(file, backend, claim(name), {status: 1, diagnostic});
    }
    function refusal(file, name, options) {
      compile(spec, file, name, original, backend, undefined, options);
      assert.deepEqual(readFileSync(original), before, "A failed compilation changed the destination");
    }
    for (const file of [sorry, pending]) {
      // The invalid final theorem also prevents export of an earlier, valid theorem.
      for (const name of ["first", "second"])
        refusal(file, name, {status: 1, diagnostic: /MM0 rejected the public specification or the proof/});
    }
    const short = {MM0_MAX_OUTPUT_BYTES: String(before.length-1)};
    refusal(mmb, "first", {status: 2, diagnostic: /configured budget/, env: short});
    refusal(mmb, "first", {status: 2, diagnostic: /configured budget/, env: {MM0_MAX_INPUT_BYTES: String(source.length-1)}});
    check(original, backend, claim("first"), {status: 2, diagnostic: /configured budget/, env: short});
    const exact = {MM0_MAX_INPUT_BYTES: String(source.length), MM0_MAX_OUTPUT_BYTES: String(before.length)};
    compile(spec, mmb, "first", original, backend, undefined, {env: exact});
    assert.deepEqual(readFileSync(original), before);
    check(original, backend, claim("first"), {env: exact});
  }
  console.log("Both backends passed the source, public-entry, wrong-theorem and byte-budget controls.");
}

// Count only instructions in the prefix actually translated. Local lemmas
// belong to that prefix, but private declarations past the last theorem do not.
function inventory(bytes) {
  const rows = [...sourceRows(bytes)];
  const end = rows.findLastIndex(r => r.kind === 6) + 1;
  const proof = new Set(), unifier = new Set();
  for (const row of rows.slice(0, end)) {
    for (const word of row.program ?? []) proof.add(word % 64);
    for (const word of row.schema ?? row.body ?? []) unifier.add(word % 64);
  }
  const sorted = set => [...set].sort((a,b) => a-b);
  return {declarations: rows.length, publicTheorems: rows.filter(r => r.kind === 6).length,
    prefix: end, proof: sorted(proof), unifier: sorted(unifier)};
}
const allProof = [16,17,18,19,20,21,22,23,24,25,26,27,28,30,31];
const allUnifier = [48,49,50,51,54];

function qualify(corpus, count) {
  const data = golden.corpora[corpus], spec = join(upstream, data.spec);
  const text = readFileSync(spec, "utf8");
  assert.equal(sha256(text), data.spec_sha256, spec);
  assert.equal(sha256(readFileSync(join(upstream, data.proof_source))), data.mm1_sha256, data.proof_source);
  // These pinned public files declare each theorem at the beginning of a line.
  const names = [...text.replace(/--[^\n]*/g, "").matchAll(/^\s*theorem\s+([A-Za-z_]\w*)/gm)].map(m => m[1]);
  const rows = golden.rows.filter(r => r[0] === corpus);
  assert.deepEqual(names, rows.map(r => r[1]), corpus + " public theorem order");
  assert.equal(names.length, count);
  assert.equal(new Set(names).size, count);
  const inputs = {}, results = [];
  const binary = format => join(work, corpus+"-"+format+".mmb");
  for (const format of ["stripped", "indexed"]) {
    const mmb = binary(format);
    run(process.env.MM0RS || "mm0-rs", ["compile", ...(format === "stripped" ? ["--strip"] : []),
      "-W", join(upstream, data.proof_source), mmb]);
    const bytes = readFileSync(mmb);
    if (format === "stripped") {
      assert.equal(bytes.readBigUInt64LE(32), 0n);
      assert.equal(sha256(bytes), data.stripped_mmb.sha256);
    } else {
      const index = bytes.readBigUInt64LE(32);
      assert.ok(index > 0n && index < BigInt(bytes.length), "Missing MMB index");
    }
    authenticate(mmb, spec);
    const ops = inventory(bytes);
    assert.deepEqual(ops, {declarations: data.total_declarations, publicTheorems: count,
      prefix: data.prefix_through_last_public_theorem, proof: data.proof_opcodes, unifier: data.unifier_opcodes});
    if (corpus !== "tutorial") {
      assert.deepEqual(ops.proof, allProof);
      assert.deepEqual(ops.unifier, allUnifier);
    }
    inputs[format] = {bytes: bytes.length, sha256: sha256(bytes), ...ops};
  }
  const pin = join(work, corpus+".pin"), out = join(work, corpus+".xpr");
  const firstPin = join(work, corpus+"-first.pin");
  let crossedPin = false;
  for (const [, name, size, entries, width, digest, pinSize, pinDigest] of rows) {
    let canonical;
    for (const format of Object.keys(inputs)) {
      const mmb = binary(format);
      const interpretation = run(process.execPath, [join(compiler, "explicit/definition-interpretation.mjs"), spec, mmb, name]);
      assert.equal(interpretation.length, pinSize, name);
      assert.equal(sha256(interpretation), pinDigest, name+" interpretation");
      if (format === "stripped") writeFileSync(pin, interpretation);
      else assert.deepEqual(interpretation, readFileSync(pin), name+" indexed interpretation");
      for (const backend of backends) {
        // A producer that exits successfully without writing must fail this test.
        writeFileSync(out, "awaiting certificate");
        compile(spec, mmb, name, out, backend, pin);
        const cert = readFileSync(out);
        assert.equal(cert.length, size, name);
        assert.equal(sha256(cert), digest, name+" certificate");
        if (canonical) assert.ok(cert.equals(canonical), name+" differs across backends or layouts");
        else canonical = cert;
        assert.equal(check(out, backend, ["--public", spec, name, "--interpretation", pin]),
          "Verified "+entries+" explicit entries at a "+width+"-byte final classifier.");
      }
    }
    if (!results.length) writeFileSync(firstPin, readFileSync(pin));
    else if (!crossedPin && !readFileSync(firstPin).equals(readFileSync(pin))) {
      // The first theorem's pin is valid in its own scope. A later opaque
      // definition requires a different interpretation in both public commands.
      const mismatch = {status: 1, diagnostic: /Pinned definition interpretation differs/};
      for (const backend of backends) {
        check(out, backend, ["--public", spec, name, "--interpretation", firstPin], mismatch);
        compile(spec, binary("indexed"), name, out, backend, firstPin, mismatch);
        assert.ok(readFileSync(out).equals(canonical), "The mismatched pin changed the destination");
      }
      crossedPin = true;
    }
    results.push(name);
    console.log(corpus, name, digest);
  }
  assert.equal(crossedPin, corpus !== "tutorial");
  return {inputs, theorems: results, crossedPin, compilerAndRecipientRuns: results.length * 2 * backends.length};
}

rejectionControls();
for (const [corpus, count] of [["tutorial",1], ["hol",55], ["peano",55]]) report.corpora[corpus] = qualify(corpus, count);
const runs = Object.values(report.corpora).reduce((sum, c) => sum + c.compilerAndRecipientRuns, 0);
assert.equal(runs, 444);
write("qualification.json", JSON.stringify(report, null, 2)+"\n");
console.log("111 public theorems, 222 theorem/backend pairs, 444 compilations and separate public checks passed.");
