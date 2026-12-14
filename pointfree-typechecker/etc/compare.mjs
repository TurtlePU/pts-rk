import assert from "node:assert/strict";
import { P, I, K, S, fullCatalogue, leaf, universe, apply, shapeTag, retained, wireUniverse, readNat, nativeForms } from "./archive-codec.mjs";
import { readFile, writeFile } from "node:fs/promises";

async function load(path) {
    const { instance } = await WebAssembly.instantiate(await readFile(path));
    const { memory, prepare, run, size } = instance.exports;
    return {
        memory,
        check(bytes) {
            const start = prepare(bytes.length) >>> 0;
            assert.equal(size(), 0);
            new Uint8Array(memory.buffer, start, bytes.length).set(bytes);
            const output = run() >>> 0, length = size() >>> 0;
            if (output) return Buffer.from(memory.buffer, output, length).toString("hex");
            assert.equal(length, 0);
            return "!";
        },
    };
}
const [archived, checker] = await Promise.all(process.argv.slice(2, 4).map(load));

const reference = {memory: archived.memory, check: x => nativeForms(archived.check(x))};
const { rows, row, expand, translate } = fullCatalogue(reference.memory);

const vectors = new Map();
let comparisons = 0;
function record(bytes, expected) {
    const key = Buffer.from(bytes).toString("hex");
    assert.equal(checker.check(bytes), expected, key);
    if (vectors.has(key)) assert.equal(vectors.get(key), expected);
    vectors.set(key, expected);
}
function compare([old, current]) {
    assert.deepEqual([...translate(old)], current);
    const expected = reference.check(old);
    record(current, expected);
    comparisons++;
    return expected;
}
const sort = a => [universe(a), wireUniverse(a)];
function scheme(f, no, ...numbers) {
    const r = row(f,no), rs = numbers.map(BigInt);
    assert.equal(rs.length, r.fields);
    return [leaf(r.oldTag,rs), expand(r,rs)];
}
const app = (f, ...xs) => f.map((fn,i) => apply(fn,...xs.map(x => x[i])));

const kept = rows.filter(retained);
const tags = new Map(kept.map(r => [shapeTag(r),r]));
assert.deepEqual([P,I,K,S].map((_, f) => kept.filter(r => r.family === f).length), [7,5,12,25]);
assert.equal(tags.size, 49);

// Translate a raw structured stream back into the reference alphabet, including partial inputs.
function referenceResult(bytes) {
    let pc = 0;
    const old = [];
    while (pc < bytes.length) {
        const tag = bytes[pc++], r = tags.get(tag);
        if (tag > 1 && !r) return "!";
        old.push(r ? r.oldTag : tag);
        const fields = r ? r.fields : tag;
        for (let i=0; i<fields; i++) {
            try {
                const [n,end] = readNat(bytes,pc);
                old.push(...universe(n).slice(1)); pc = end;
            } catch { return "!"; }
        }
    }
    return reference.check(old);
}
const zeroAtoms = [sort(0), ...rows.map(r => scheme(r.family,r.no,...Array(r.fields).fill(0)))];
for (const f of zeroAtoms) for (const x of zeroAtoms) compare(app(f,x));

const ranks = [0n,1n,254n,255n,256n,65_280n,1n<<60n];
for (let offset=0; offset<ranks.length; offset++) {
    compare(sort(ranks[offset]));
    for (const r of rows) {
        const rs = Array.from({length:r.fields}, (_,j) => ranks[(offset+j)%ranks.length]);
        assert.notEqual(compare(scheme(r.family,r.no,...rs)), "!");
    }
}

// Fully saturated dependent S, open readback under a binder, and conversion without eta.
const zero = sort(0), id = scheme(I,1,0), k = scheme(K,1,1,0);
const b = scheme(P,4,0,0), g = scheme(P,4,0,7);
const c = app(k,scheme(P,5,0,1),zero,scheme(I,3,0));
const f = app(k,scheme(I,2,0),zero,id);
const s = app(scheme(S,1,0,0,1),zero,b,c,f,g,sort(2));
assert.equal(compare(s), compare(app(id,sort(7))));
assert.notEqual(compare(s), "!");
assert.equal(compare(app(s,zero)), "!");
const long = app(scheme(P,6,0,0),zero), short = app(scheme(I,1,1),scheme(P,5,0,0));
assert.notEqual(compare(long), compare(short));
const dep = app(scheme(P,1,0,0),zero,app(long,b));
assert.equal(compare(app(scheme(I,1,1),dep,app(id,zero))), compare(app(id,zero)));
const identity = app(id,zero,sort(7));
assert.equal(compare(identity), "00070000");
for (let i=0; i<s[1].length; i++) {
    const prefix = s[1].slice(0,i);
    record(prefix,referenceResult(prefix));
}
const identityType = [2,0,1,1,0,0,0x79,0,0];
const expectedType = reference.check(leaf(row(I,2).oldTag,[0]));
assert.notEqual(expectedType,"!");
record(identityType,expectedType);

// A tag followed by exactly its number of zero rank fields is a closed leaf.
for (let tag=0; tag<256; tag++) for (let n=0; n<=5; n++) {
    const bytes = [tag,...Array(n).fill(0)], r = tags.get(tag);
    const expected = tag === 1 && n === 1 ? reference.check(universe(0))
        : r && n === r.fields ? reference.check(leaf(r.oldTag,Array(n).fill(0))) : "!";
    record(bytes, expected);
}
for (const input of [[],[0],[1,255],[2,0,255],[1,0,1,0],[1,0,0],[255,0,0,0,0]]) record(input,"!");
// A long sequence of zero-rank operands followed by applications crosses a page.
const large = [...Array(33000).fill([1,0]).flat(), 0];
assert.equal(checker.check(large), "!");
await writeFile(process.argv[4], [...vectors].map(([input,expected]) => input+":"+expected).join("\n")+"\n");
const accepted = [...vectors.values()].filter(x => x !== "!").length;
console.log(comparisons+" reference comparisons, including every full-catalogue atom at seven rank assignments.");
console.log(vectors.size+" distinct JVM vectors ("+accepted+" accepted, "+(vectors.size-accepted)+" rejected).");
console.log("All 256 head bytes checked at six arities. Wasm crossed a 64 KiB memory page.");

// Use the original reference order and six rank assignments so the generated goals
// can also be compared byte for byte with the archived Rocq proof script.
const names = ["Product", "Identity", "Constant", "Substitution"];
const ranksForRocq = [[0,0,0,0], [3,3,3,3], [4,1,2,0], [0,4,1,2], [1,0,4,2], [2,1,0,4]];
const rocqCases = [];
for (const r of rows) for (const ranks of ranksForRocq) {
    const args = ranks.slice(0, r.fields);
    const module = names[r.family] + "Catalogue";
    const head = `${module}.${"PIKS"[r.family]}${r.no}`;
    const scheme = r.family === S ? `${module}.make ${head} ${ranks.join(" ")}` : `${head} ${args.join(" ")}`;
    const input = expand(r, args.map(BigInt));
    rocqCases.push([Buffer.from(input).toString("hex"), module, scheme].join("\t"));
}
await writeFile(process.argv[5], rocqCases.join("\n") + "\n");
