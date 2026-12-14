import assert from "node:assert/strict";
import {spawnSync} from "node:child_process";
import {existsSync, mkdtempSync, readFileSync, writeFileSync} from "node:fs";
import {join, resolve} from "node:path";
import {verifySource, verifyTarget, verificationDefaults, VerificationLimit} from "../verification.mjs";
import {checkLets} from "../let-check.mjs";
import {assembleReuse, reuseSpec} from "./reuse-fixture.mjs";
import {app, arrow, encode, lam, pi, u0} from "./target.mjs";

const build = resolve(process.argv[2]);
const compiler = resolve(process.argv[3]);
const work = mkdtempSync(join(build, "verification-limits-"));
const spec = join(work, "reuse.mm0");
writeFileSync(spec, reuseSpec);
const light = assembleReuse(work, 16);
const heavy = assembleReuse(work, 20);
verifySource(Buffer.from(reuseSpec), readFileSync(heavy), true, verificationDefaults);

function compile(args, env = {}) {
  const result = spawnSync(process.execPath, [join(compiler, "compile.mjs"), build, ...args], {
    encoding: "utf8", timeout: 15000, killSignal: "SIGKILL",
    env: {...process.env,
      MM0_VERIFY_TIMEOUT_MS: String(verificationDefaults.timeoutMs),
      PTSRK_CHECK_MEMORY_MIB: String(verificationDefaults.memoryMiB), ...env},
  });
  if (result.error) throw result.error;
  return result;
}

const output = join(work, "output.bin"), absent = join(work, "absent.bin");
let result = compile([spec, light, "top", output, "wasm", "binding-calls"]);
assert.equal(result.status, 0, result.stderr);
const accepted = readFileSync(output);
assert.equal(accepted.length, 853);

let shared;
for (const backend of ["wasm", "jvm"]) {
  const destination = join(work, backend + "-shared.bin");
  result = compile([spec, heavy, "top", destination, backend, "binding-calls"]);
  assert.equal(result.status, 0, result.stderr);
  const proof = readFileSync(destination);
  if (shared) assert.deepEqual(proof, shared);
  shared = proof;
}
assert.equal(shared.length, 1045);
const bounded = join(build, "checker-bounded.wasm");
assert.throws(() => verifyTarget(bounded, shared, verificationDefaults), error =>
  error instanceof VerificationLimit && error.message === "PTS-rk verification exceeded the 64 MiB Wasm memory budget");

const fixture = join(compiler, "fixtures", "projections");
const tiny = dest => [fixture + ".mm0", fixture + ".mmb", "first", dest, "wasm", "projection", "native"];
result = compile(tiny(absent), {MM0_VERIFY_TIMEOUT_MS: "1"});
assert.equal(result.status, 2, result.stderr);
assert.match(result.stderr, /PTS-rk verification timed out after 1 ms/);
assert.equal(existsSync(absent), false);
result = compile(tiny(output), {MM0_VERIFY_TIMEOUT_MS: "1"});
assert.equal(result.status, 2, result.stderr);
assert.deepEqual(readFileSync(output), accepted);

const stalled = join(work, "stalled-mm0-c");
writeFileSync(stalled, "#!/bin/sh\nwhile :; do :; done\n", {mode: 0o700});
result = compile(tiny(absent), {MM0C: stalled, MM0_VERIFY_TIMEOUT_MS: "1000"});
assert.equal(result.status, 2, result.stderr);
assert.match(result.stderr, /MM0 proof verification timed out after 1000 ms/);
assert.equal(existsSync(absent), false);

// Each half is well formed, but first's proof projects the other premise.
const first = readFileSync(join(compiler, "fixtures", "first.bin"));
const second = readFileSync(join(compiler, "fixtures", "second.bin"));
const wrongClaim = Buffer.concat([first.subarray(0, 23), second.subarray(23)]);
assert.throws(() => verifyTarget(bounded, wrongClaim, verificationDefaults),
  {message: "PTS-rk rejected the subject at the requested type"});

const stock = await WebAssembly.compile(readFileSync(join(build, "checker.wasm")));
function check(bytes) {
  const {exports: c} = new WebAssembly.Instance(stock);
  const pointer = c.prepare(bytes.length);
  new Uint8Array(c.memory.buffer, pointer, bytes.length).set(bytes);
  return c.check() === 1;
}
const pair = (term, type) => Buffer.concat([encode(term), encode(type)]);
const context = [["P", u0], ["Q", u0], ["p", "P"], ["q", "Q"]];
const letTerm = (x, domain, body, value) => app(lam([[x, domain]], body), value);
const two = arg => lam(context, letTerm("x", "P", letTerm("y", "P", "y", "x"), arg));
for (const [bytes, expected] of [
  [pair(two("p"), pi(context, "P")), true],
  [pair(two("q"), pi(context, "P")), false],
  [pair(two("p"), pi(context, "Q")), false],
]) {
  assert.equal(check(bytes), expected);
  assert.equal(checkLets(bytes, check), expected);
}
const dependent = pair(lam([["P", u0]], letTerm("A", u0, lam([["a", "A"]], "a"), "P")),
  pi([["P", u0]], arrow("P", "P")));
assert.ok(check(dependent));
assert.equal(checkLets(dependent, check), false);
console.log("Verification limits passed, including segmented lemma checks within the stock checker's memory cap.");
console.log("Verification limit artifacts:", work);
