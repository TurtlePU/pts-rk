import assert from "node:assert/strict";
import { createReadStream } from "node:fs";
import { readFile } from "node:fs/promises";
import { createInterface } from "node:readline";
import { pathToFileURL } from "node:url";

async function load(path) {
    const { instance } = await WebAssembly.instantiate(await readFile(path));
    return instance.exports;
}

function prepare(module, input) {
    const start = module.prepare(input.length) >>> 0;
    assert.equal(module.size(), 0);
    new Uint8Array(module.memory.buffer, start, input.length).set(input);
}

function run(module, input) {
    prepare(module, input);
    const address = module.run() >>> 0;
    const length = module.size() >>> 0;
    if (address === 0) {
        assert.equal(length, 0);
        return "!";
    }
    assert.ok(length > 0);
    return Buffer.from(module.memory.buffer, address, length).toString("hex");
}

function check(module, input) {
    prepare(module, input);
    const result = module.check();
    assert.equal(module.size(), 0);
    return String(result);
}

const [direct, pointfree] = await Promise.all(process.argv.slice(2, 4).map(load));
const archived = await load(process.argv[5]);
const { fullCatalogue, encodeNat: natBytes, nativeForms } = await import(pathToFileURL(process.argv[6]));
const { translate } = fullCatalogue(archived.memory);
const normalForms = new Map();
function runBothPointfree(certificate) {
    const bytes = Buffer.from(certificate, "hex");
    const result = run(archived, bytes);
    assert.equal(run(pointfree, translate(bytes)), nativeForms(result), "telescope checker " + certificate);
    return result;
}
function pointfreeForms(certificate) {
    if (normalForms.has(certificate)) return normalForms.get(certificate);
    const result = runBothPointfree(certificate);
    assert.notEqual(result, "!");
    const bytes = Buffer.from(result, "hex");
    let end = 0, pending = 1;
    while (pending > 0) {
        assert.ok(end < bytes.length);
        const tag = bytes[end++];
        pending--;
        if (tag === 0) {
            end = bytes.indexOf(0, end) + 1;
            assert.ok(end > 0);
        } else if (tag === 1) end += 4;
        else { assert.ok(tag >= 2 && tag <= 4); pending += 2; }
    }
    assert.ok(end < bytes.length);
    const forms = [result.slice(0, 2 * end), result.slice(2 * end)];
    normalForms.set(certificate, forms);
    return forms;
}

const lines = createInterface({ input: createReadStream(process.argv[4]), crlfDelay: Infinity });
let accepted = 0, rejected = 0, claims = 0, paired = 0;
for await (const line of lines) {
    const [kind, raw, reference, expected] = line.split("\t");
    const input = Buffer.from(raw, "hex");
    if (kind === "C") {
        assert.equal(check(direct, input), expected, "claim " + raw);
        claims++;
    } else if (kind === "P") {
        const [subject, candidate] = reference.split(":");
        const matches = pointfreeForms(subject)[1] === pointfreeForms(candidate)[0];
        assert.equal(matches ? "1" : "0", expected, "pointfree claim " + reference);
        assert.equal(check(direct, input), expected, "substitution claim " + raw);
        paired++;
    } else {
        assert.equal(kind, "T");
        assert.equal(run(direct, input), expected, "substitution " + raw);
        assert.equal(nativeForms(runBothPointfree(reference)), expected, "pointfree " + reference);
        if (expected === "!") rejected++; else accepted++;
    }
}
assert.ok(accepted > 700 && rejected > 8_000);
assert.equal(claims, 2 * accepted);
assert.ok(paired > 4_489);
console.log(`All three Wasm modules match Kotlin on ${accepted} accepted and ${rejected} rejected inputs; ${claims} claims checked.`);
console.log(`${paired} independently paired subject/classifier judgements agree in all five implementations.`);

const concat = (...parts) => Buffer.concat(parts);
const sort = n => concat(Buffer.of(0), natBytes(BigInt(n)));
const variable = i => concat(Buffer.of(1), natBytes(i));
const binary = tag => (a, b) => concat(Buffer.from([tag]), a, b);
const app = binary(2), lam = binary(3), pi = binary(4);
const u = sort(0), seven = sort(7), x = variable(0), outer = variable(1);
const id = lam(u, x), arrow = pi(u, u);
const k = lam(u, lam(u, outer));
function expect(term, value, type) {
    assert.equal(run(direct, term), concat(value, type).toString("hex"));
    assert.equal(check(direct, concat(term, type)), "1");
}
expect(lam(u, app(k, x)), k, pi(u, arrow));
expect(app(lam(app(id, u), x), seven), seven, u);
expect(lam(arrow, x), lam(arrow, x), pi(arrow, arrow));
expect(lam(arrow, lam(u, app(outer, x))), lam(arrow, lam(u, app(outer, x))), pi(arrow, arrow));
const omega = lam(u, app(x, x));
for (const term of [app(omega, omega), app(lam(u, seven), app(u, u)), lam(id, u), pi(u, id),
                    variable(0xffff_ffff), lam(u, outer), app(arrow, u)])
    assert.equal(run(direct, term), "!");
for (const bad of [Buffer.alloc(0), concat(u, u), Buffer.from([0, 255]), Buffer.from([1, 0, 0, 0])])
    assert.equal(run(direct, bad), "!");
const applied = app(id, seven);
for (let n = 0; n < applied.length; n++) assert.equal(run(direct, applied.subarray(0, n)), "!");
for (let tag = 5; tag <= 255; tag++) assert.equal(run(direct, Buffer.from([tag])), "!");
for (const bad of [u, concat(u, id), concat(u, sort(1)), concat(u, u, u), concat(omega, u)])
    assert.equal(check(direct, bad), "0");

// A balanced input grows the arena past one page without exhausting the call stack.
let big = u;
for (let depth = 0; depth < 10; depth++) big = app(app(k, big), big);
expect(big, u, u);
for (const n of [32767n, 32768n, (1n << 63n) - 1n]) expect(sort(n), sort(n), u);
assert.equal(run(direct, Buffer.from("008007", "hex")), "!");
for (let size = 1; size < sort(32768).length; size++) assert.equal(run(direct, sort(32768).subarray(0,size)), "!");
// An inferred rank can exceed the wire range even when the input fits.
const maxU = sort((1n << 63n) - 1n);
const wide = lam(maxU, pi(x, u));
assert.equal(check(direct, concat(wide, pi(maxU, u))), "0");
prepare(direct, wide);
assert.throws(() => direct.run(), WebAssembly.RuntimeError);
assert.throws(() => direct.prepare(-1), WebAssembly.RuntimeError);
expect(seven, seven, u);
console.log("Direct syntax, malformed inputs, memory growth and reuse passed.");
