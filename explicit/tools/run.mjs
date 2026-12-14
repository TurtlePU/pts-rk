import { readSync, writeSync } from 'node:fs';
import { readFile } from 'node:fs/promises';
import { pathToFileURL } from 'node:url';

function writeStdout(bytes) {
  while (bytes.length) {
    const written = writeSync(1, bytes);
    if (!written) throw new Error('Short write to stdout');
    bytes = bytes.subarray(written);
  }
}

export async function kernel(unit, directory = new URL('../bin/', import.meta.url),
                             read = buffer => readSync(0, buffer), write = writeStdout) {
  const wasm = await readFile(new URL(unit + '.wasm', directory));
  const { instance } = await WebAssembly.instantiate(wasm, { stdin: {
    read(offset, size) { return read(new Uint8Array(instance.exports.memory.buffer, offset, size)); }
  }, stdout: {
    write(offset, size) { write(new Uint8Array(instance.exports.memory.buffer, offset, size)); }
  } });
  return instance.exports;
}

function append(module, bytes, offset) {
  const end = offset + bytes.length;
  if (end > 0x7fffffff) throw new RangeError('Input exceeds signed byte range');
  module.ensure(Math.ceil(end / 8));
  new Uint8Array(module.memory.buffer, offset, bytes.length).set(bytes);
  return end;
}

export function load(module, bytes) {
  append(module, bytes, 0);
}

function evaluate(module, name, length) {
  if (name === 'check') return module.check(length);
  const start = module.elaborate(length);
  return new Uint8Array(module.memory.buffer, start, module.outputSize());
}

export function run(module, name, bytes) {
  load(module, bytes);
  const result = evaluate(module, name, bytes.length);
  return name === 'check' ? result : Buffer.from(result);
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  const name = process.argv[2];
  if (name !== 'check' && !(name === 'elaborate' && process.argv.length === 3)) {
    console.error('Expected check or elaborate');
    process.exit(2);
  }
  const module = await kernel(name === 'check' ? 'checker' : 'elaborator');
  try {
    if (name === 'check') {
      module.checkStdin();
      console.log('accepted');
    } else {
      module.elaborateStdin();
    }
  } catch (err) {
    const invalid = err instanceof WebAssembly.RuntimeError && !module.resource.value && !/stack/i.test(err.message);
    const reason = module.resource.value ? 'Arena capacity exhausted' : err.message;
    console.error(invalid ? 'Certificate rejected' : reason);
    process.exitCode = invalid ? 1 : 2;
  }
}
