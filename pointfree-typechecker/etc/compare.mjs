import assert from "node:assert/strict";
import { readFile } from "node:fs/promises";
import { createInterface } from "node:readline";

const { instance } = await WebAssembly.instantiate(await readFile(process.argv[2]));
const { memory, prepare, run, size } = instance.exports;
const lines = createInterface({ input: process.stdin, crlfDelay: Infinity });
let count = 0, accepted = 0, rejected = 0;
for await (const line of lines) {
    if (count < 2) {
        const [offset, length] = count === 0 ? [32, 17] : [64, 66 * 4];
        assert.equal(Buffer.from(memory.buffer, offset, length).toString("hex"), line);
    } else {
        const [source, expected] = line.split(":");
        const data = Buffer.from(source, "hex");
        const start = prepare(data.length) >>> 0;
        assert.equal(size(), 0);
        new Uint8Array(memory.buffer, start, data.length).set(data);
        const result = run() >>> 0;
        if (expected === "!") {
            assert.equal(result, 0, source);
            assert.equal(size(), 0, source);
            rejected++;
        } else {
            assert.ok(result, source);
            assert.equal(Buffer.from(memory.buffer, result, size() >>> 0).toString("hex"), expected, source);
            accepted++;
        }
    }
    count++;
}
assert.ok(accepted > 400 && rejected > 4_000, "incomplete Kotlin corpus");
assert.equal(accepted + rejected, count - 2);
console.log("17 telescope bytes, 264 row bytes;", accepted, "accepted,", rejected, "rejected against Kotlin");

// Force growth across a page, an exact two-page fit, then a one-byte overflow.
const base = prepare(0) >>> 0;
assert.throws(() => prepare(2 ** 32 - base), WebAssembly.RuntimeError);
function oneSort(digits) {
    const length = digits + 2, start = prepare(length) >>> 0;
    const bytes = new Uint8Array(memory.buffer, start, length);
    bytes.fill(1);
    bytes[length - 1] = 0;
    return run() >>> 0;
}
const overhead = oneSort(1) + size() - 2;
const digits = Math.floor((2 * 65_536 - overhead) / 2);
const end = oneSort(digits) + size();
assert.ok(end === 131_072 || end === 131_071);
assert.throws(() => oneSort(digits + 1), WebAssembly.RuntimeError);
assert.equal(prepare(0), base);
assert.equal(run(), 0);
console.log("Two-page run ends at byte", end, "and the next larger rank traps");
