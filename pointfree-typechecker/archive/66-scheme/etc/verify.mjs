import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { readFile } from "node:fs/promises";

const paths = process.argv.slice(2);
if (!paths.length) paths.push("typechecker.wasm");
const modules = await Promise.all(paths.map(async path =>
    (await WebAssembly.instantiate(await readFile(path))).instance.exports));

function treeEnd(bytes, at) {
    const tag = bytes[at++];
    if (tag === 0) {
        const zero = bytes.indexOf(0, at);
        assert.ok(zero >= at);
        return zero + 1;
    }
    if (tag === 1) { assert.ok(at + 4 <= bytes.length); return at + 4; }
    assert.ok(tag >= 2 && tag <= 4);
    return treeEnd(bytes, treeEnd(bytes, at));
}

function execute(m, input) {
    const p = m.prepare(input.length) >>> 0;
    new Uint8Array(m.memory.buffer, p, input.length).set(input);
    const out = m.run() >>> 0, n = m.size() >>> 0;
    if (!out) { assert.equal(n, 0); return null; }
    const bytes = Array.from(new Uint8Array(m.memory.buffer, out, n));
    const cut = treeEnd(bytes, 0);
    assert.equal(treeEnd(bytes, cut), n);
    return [bytes.slice(0, cut), bytes.slice(cut)];
}
const reference = createHash("sha256");
let accepted = 0, rejected = 0;
function check(input) {
    const answer = execute(modules[0], input);
    reference.update(JSON.stringify([input, answer]) + "\n");
    for (const other of modules.slice(1)) assert.deepEqual(execute(other, input), answer);
    if (answer) accepted++; else rejected++;
    return answer;
}

function rank(n) {
    const digits = [];
    for (n = BigInt(n); n; n = (n - 1n) / 255n) digits.push(Number((n - 1n) % 255n) + 1);
    return digits.reverse().concat(0);
}
const atom = (tag, ...ranks) => [tag, ...ranks.flatMap(rank)];
const app = (f, ...xs) => xs.reduce((term, x) => [...term, ...x, 0], f);
const u = n => atom(1, n), sort = n => [0, ...rank(n)];
function arity(tag) {
    if (tag === 1) return 1;
    if (tag <= 12) return [2, 5, 6, 7].includes(tag) ? 2 : 3;
    if (tag <= 19) return tag <= 16 ? 1 : 2;
    if (tag <= 37) return tag <= 25 ? 2 : 3;
    return tag <= 45 ? 3 : 4;
}
const ranks = [[0,0,0,0], [1,2,3,4], [8,2,1,5], [1,8,2,5], [1,2,8,5], [8,8,8,8],
               [254,255,256,65280], [65280,1,255,256]];
const leaves = [];
for (let tag = 1; tag <= 67; tag++) {
    for (const row of ranks) assert.ok(check(atom(tag, ...row.slice(0, arity(tag)))));
    leaves.push(atom(tag, ...ranks[0].slice(0, arity(tag))));
}
for (const f of leaves) for (const x of leaves) check(app(f, x));

const id = app(atom(13, 0), u(0)), v = [1, 0, 0, 0, 0];
assert.deepEqual(check(app(id, u(7))), [sort(7), sort(0)]);
assert.deepEqual(check(app(atom(2, 0, 0), u(0), id)), [[4, ...sort(0), ...v], sort(1)]);
assert.notDeepEqual(check(app(atom(13, 0), u(7)))[0], check(app(atom(13, 0), u(8)))[0]);
const long = app(atom(7, 0, 0), u(0)), short = app(atom(13, 1), atom(6, 0, 0));
assert.deepEqual(check(app(long, id)), check(id));
const [lt, lty] = check(long), [st, sty] = check(short);
assert.deepEqual(lty, sty); assert.notDeepEqual(lt, st);
const product = app(atom(2, 0, 0), u(0), app(long, atom(5, 0, 0)));
assert.deepEqual(check(app(atom(13, 1), product, id)), check(id));

const k = atom(20, 0, 0), seven = atom(5, 0, 7);
const s = app(atom(38, 0, 0, 1), u(0), atom(5, 0, 0), atom(23, 0, 0), k, seven, u(3));
assert.deepEqual(check(s), check(app(k, u(3), u(7))));
const z = atom(14, 2), w = atom(14, 6);
assert.equal(check(app(s, w)), null);
assert.deepEqual(check(app(s, z, w)), check(z));
assert.equal(check(app(k, u(0), u(7), u(4), u(0))), null);
const first = app(k, u(0), u(0)), second = app(atom(20, 1, 0), atom(6, 0, 0), u(0), id);
for (const [f, n] of [[first, 9], [second, 7]]) {
    const result = app(atom(38, 0, 0, 0), u(0), atom(5, 0, 0), atom(33, 0, 0, 0), f, seven, u(9));
    assert.deepEqual(check(result), [sort(n), sort(0)]);
}

for (let byte = 0; byte < 256; byte++) assert.equal(check([byte]), null);
for (const bad of [[], [1,255], [2,0], [1,0,0], [1,0,1,0], app(u(0), u(0))])
    assert.equal(check(bad), null);
for (const r of [0, 1, 254, 255, 256, 510, 65279, 65280]) {
    assert.deepEqual(check(atom(14, r))[1], sort(r + 1));
    assert.deepEqual(check(atom(21, 0, r))[1], sort(r + 1));
}
assert.deepEqual(check([14, ...Array(40).fill(255), 0])[1], [0, ...Array(41).fill(1), 0]);
const wide = Array(70000).fill(1);
assert.deepEqual(check([1, ...wide, 0]), [[0, ...wide, 0], sort(0)]);
for (const m of modules) {
    assert.equal(m.size(), wide.length + 4);
    assert.ok(m.run()); assert.equal(m.size(), wide.length + 4);
    m.prepare(0); assert.equal(m.size(), 0); assert.equal(m.run(), 0);
}
// The archived reference port produced this digest over the ordered input/result pairs.
assert.equal(reference.digest("hex"), "aabf5bdee22e2e1db3cfb3eedd0d4ba488429fcab3a37fbbd01094370541809e");
console.log(accepted, "accepted,", rejected, "rejected on", modules.length, "module(s)");
