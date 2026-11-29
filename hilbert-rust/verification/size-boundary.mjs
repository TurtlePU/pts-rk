// Run with node --wasm-max-mem-pages=2.
import assert from "node:assert/strict";
import { readFile } from "node:fs/promises";

const binary = await readFile(new URL("../wasm/hilbert.wasm", import.meta.url));
const { instance } = await WebAssembly.instantiate(binary);
const { memory, prepare, run, size } = instance.exports;
const base = prepare(0) >>> 0;
assert.equal(base, 3232);
assert.throws(() => prepare(2 ** 32 - base), WebAssembly.RuntimeError);
assert.equal(memory.buffer.byteLength, 65536);
console.log("Input base", base, "last reservable length by address arithmetic", 2 ** 32 - 1 - base);

for (const digits of [63875, 63876]) {
    const length = digits + 2;
    const start = prepare(length) >>> 0;
    const input = new Uint8Array(memory.buffer, start, length);
    input.fill(1); // universe tag and positive rank digits
    input[length - 1] = 0;
    if (digits === 63876) {
        assert.throws(() => run(), WebAssembly.RuntimeError);
        console.log(length, "input bytes fit, run trapped at two pages");
    } else {
        const output = run() >>> 0;
        assert.equal(output, start + length + 84);
        assert.equal(size(), digits + 4);
        assert.equal(output + size(), 2 * 65536);
        const bytes = new Uint8Array(memory.buffer, output, size());
        assert.equal(bytes[0], 0);
        assert.ok(bytes.subarray(1, digits + 1).every(byte => byte === 1));
        assert.ok(bytes.subarray(digits + 1).every(byte => byte === 0));
        console.log(length, "input bytes accepted, output ends at", output + size());
    }
}
