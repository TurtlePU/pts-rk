import assert from "node:assert/strict";
import { execFileSync, spawnSync } from "node:child_process";
import { mkdtempSync, readFileSync } from "node:fs";
import { join, resolve } from "node:path";
import {assembleReuse, reuseSpec} from "./reuse-fixture.mjs";

const [buildArg, ...requested] = process.argv.slice(2);
assert.ok(buildArg, "usage: node reuse-benchmark.mjs BUILD_DIR [DEPTH...]");
const depths = requested.length ? requested.map(Number) : [4, 8, 12, 16];
assert.ok(depths.every(n => Number.isInteger(n) && n >= 1 && n <= 20), "depths must be between 1 and 20");
const build = resolve(buildArg);
const work = mkdtempSync(join(build, "reuse-benchmark-"));
console.log("Reuse benchmark inputs:", work);

async function wasm(name) {
  return (await WebAssembly.instantiate(readFileSync(join(build, name + ".wasm")))).instance.exports;
}
const reader = await wasm("binding-mmb");
const linker = await wasm("binding");
const check = `
import fs from 'node:fs';
const {exports: c} = (await WebAssembly.instantiate(fs.readFileSync(process.argv[1]))).instance;
const pair = fs.readFileSync(0);
new Uint8Array(c.memory.buffer, c.prepare(pair.length), pair.length).set(pair);
const start = performance.now();
const result = c.check();
console.log(JSON.stringify({checkMs: performance.now() - start, memory: c.memory.buffer.byteLength}));
if (result !== 1) process.exitCode = 1;
`;

for (const depth of depths) {
  const mmbPath = assembleReuse(work, depth);
  execFileSync(process.env.MM0C || "mm0-c", [mmbPath], {input: reuseSpec, stdio: ["pipe", "ignore", "pipe"]});
  const mmb = readFileSync(mmbPath);

  const start = performance.now();
  new Uint8Array(reader.memory.buffer).set(mmb);
  const normalized = reader.readCalls(mmb.length, 1);
  assert.ok(normalized > 0);
  new Uint8Array(linker.memory.buffer).set(new Uint8Array(reader.memory.buffer, 1048576, normalized));
  const candidate = linker.linkCalls(normalized);
  assert.ok(candidate > 0);
  const pair = Buffer.from(new Uint8Array(linker.memory.buffer, 2097152, candidate));
  const lowerMs = performance.now() - start;

  const trial = spawnSync(process.execPath, ["--input-type=module", "-e", check, join(build, "checker.wasm")],
    { input: pair, encoding: "utf8", timeout: 4000, killSignal: "SIGKILL" });
  const result = {depth, mmb: mmb.length, candidate, lowerMs};
  if (trial.error?.code === "ETIMEDOUT") {
    console.log(JSON.stringify({...result, checker: "deadline exceeded", deadlineMs: 4000}));
  } else {
    if (trial.error) throw trial.error;
    assert.equal(trial.status, 0, trial.stderr + trial.stdout);
    console.log(JSON.stringify({...result, checker: "accepted", ...JSON.parse(trial.stdout)}));
  }
}
