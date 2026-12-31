import { readFile } from 'node:fs/promises';
import { arch, cpus, release } from 'node:os';
import { kernel, load } from './run.mjs';

const bytes = await readFile(new URL('../examples/consistency.xpr', import.meta.url));
const mod = await kernel('checker');
load(mod, bytes);
function batch(n) {
  let accepted = 0;
  const start = process.hrtime.bigint();
  for (let i = 0; i < n; ++i) accepted += mod.check(bytes.length);
  const elapsed = Number(process.hrtime.bigint() - start);
  if (accepted !== n) throw new Error('Checker failed');
  return elapsed / n / 1000;
}
const iterations = 500;
batch(iterations);
const samples = Array.from({length: 11}, () => batch(iterations));
const median = [...samples].sort((a,b) => a-b)[5];
console.log(JSON.stringify({bytes: bytes.length, cpu: cpus()[0]?.model, arch: arch(),
  osRelease: release(), node: process.version, v8: process.versions.v8,
  warmup: iterations, iterations, microsecondsPerCheck: samples, median}, null, 2));
