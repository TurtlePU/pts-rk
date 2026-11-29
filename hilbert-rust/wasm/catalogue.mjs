// Reuse the reference label list and emit fresh equations from a WASM module.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";

const [binary, reference] = process.argv.slice(2);
const wasm = (await WebAssembly.instantiate(readFileSync(binary))).instance.exports;
const lines = readFileSync(reference, "utf8").split("\n");
console.log(lines.slice(0, 2).join("\n"));
let count = 0;
for (const line of lines.filter(line => line.startsWith("Goal "))) {
    const label = line.slice("Goal CatalogueHilbert.subject ".length, line.indexOf(" = "));
    const [, family, number, params] = label.match(/Catalogue\.([PIKS])(\d+) ([\d ]+)\)\)$/);
    const i = Number(number), ranks = params.split(" ").map(Number);
    if (family === "S" && i <= 8) ranks.pop();
    const base = {P: 2, I: 13, K: 20, S: 38}[family];
    assert.ok(ranks.every(r => r >= 0 && r <= 255)); // the six reference assignments
    const bytes = [base + i - 1, ...ranks.flatMap(r => r ? [r, 0] : [0])];
    const p = wasm.prepare(bytes.length) >>> 0;
    new Uint8Array(wasm.memory.buffer, p, bytes.length).set(bytes);
    let at = wasm.run() >>> 0;
    assert.ok(at);
    const end = at + wasm.size(), data = new DataView(wasm.memory.buffer);
    function tree() {
        const tag = data.getUint8(at++);
        if (tag === 0) {
            let rank = 0, digit;
            while ((digit = data.getUint8(at++))) rank = 255 * rank + digit;
            return "(𝓤 " + rank + ")";
        }
        if (tag === 1) {
            let index = "fzero";
            const n = data.getUint32(at, true); at += 4;
            for (let j = 0; j < n; j++) index = "(fsucc " + index + ")";
            return "(var " + index + ")";
        }
        assert.ok(2 <= tag && tag <= 4);
        return "(" + ["app", "lam", "Π"][tag - 2] + " " + tree() + " " + tree() + ")";
    }
    console.log("Goal CatalogueHilbert.subject " + label + " = " + tree() +
                " /\\ CatalogueHilbert.declared_type " + label + " = " + tree() + ".");
    assert.equal(at, end);
    console.log("Proof. split; vm_compute; reflexivity. Qed.");
    count++;
}
assert.equal(count, 396);
