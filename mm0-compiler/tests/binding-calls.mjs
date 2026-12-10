import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { mkdtempSync, readFileSync, writeFileSync } from "node:fs";
import { join, resolve } from "node:path";
import { fileURLToPath } from "node:url";
import { app, arrow, encode, lam, pi, u0, u1 } from "./target.mjs";

const [buildArg, compilerArg] = process.argv.slice(2);
assert.ok(buildArg && compilerArg, "usage: node binding-calls.mjs BUILD_DIR COMPILER_DIR");
const build = resolve(buildArg), cli = join(resolve(compilerArg), "compile.mjs");
const work = mkdtempSync(join(build, "binding-calls-"));
const fixtures = fileURLToPath(new URL("./fixtures/", import.meta.url));
const fixture = file => join(fixtures, file);
function run(bin, args, input, env = process.env) {
  const p = spawnSync(bin, args, { input, env, encoding: "utf8", timeout: 30000 });
  if (p.error) throw p.error;
  assert.equal(p.signal, null, bin + " terminated by " + p.signal);
  return p;
}
function success(p) { assert.equal(p.status, 0, p.stderr + p.stdout); }
function compileSource(source, label) {
  const dest = join(work, label + ".mmb");
  success(run(process.env.MM0RS || "mm0-rs", ["compile", "--strip", "-W", source, dest]));
  return dest;
}
function oracle(spec, proof) {
  return run(process.env.MM0C || "mm0-c", [proof], readFileSync(spec));
}
function save(file, content) {
  const dest = join(work, file);
  writeFileSync(dest, content);
  return dest;
}

const dummySpec = fixture("dummy.mm0"), spec = fixture("binding-calls.mm0");
const dummy = compileSource(fixture("dummy.mm1"), "dummy");
const nested = compileSource(fixture("binding-calls.mm1"), "nested");
const shared = compileSource(fixture("binding-calls-shared.mm1"), "shared");
const text = readFileSync(spec, "utf8"), source = readFileSync(fixture("binding-calls.mm1"), "utf8");
const exported = compileSource(save("public.mm1", source.replace("theorem relay", "pub theorem relay")), "public");
const publicSpec = save("public.mm0", text.replace("theorem routed",
  "theorem relay {_x _y: obj} (C: wff _x): $ C $ > $ C $;\ntheorem routed"));
// A call of a nullary rule with no premises occupies a single graph word.
// The public telescope also includes axioms declared after the selection.
const nullarySource = `strict provable sort wff;
term goal: wff;
axiom before: $ goal $;
pub theorem early: $ goal $ = 'before;
axiom later: $ goal $;
pub theorem follow: $ goal $ = 'early;
`;
const nullary = compileSource(save("nullary.mm1", nullarySource), "nullary");
const nullarySpec = save("nullary.mm0", nullarySource.replaceAll("pub ", "").replace(/ = '[^;]*;/g, ";"));
for (const [s, b] of [[dummySpec,dummy], [spec,nested], [spec,shared], [publicSpec,exported], [nullarySpec,nullary]]) success(oracle(s, b));

// Pin the upstream proof operations. Public declaration ordinals and binary
// theorem indices differ when there are private lemmas.
function lastBody(path) {
  const bytes = readFileSync(path);
  function cmd(i) {
    const width = [0,1,2,4][bytes[i] >>> 6];
    return { op: bytes[i] & 63, n: width ? bytes.readUIntLE(i + 1, width) : 0, next: i + 1 + width };
  }
  let body = [];
  for (let i = bytes.readUInt32LE(24); bytes[i];) {
    const stmt = cmd(i), end = i + stmt.n;
    assert.ok(end >= stmt.next && end <= bytes.length);
    if (stmt.op === 6) {
      body = [];
      for (let k = stmt.next; k < end;) {
        const c = cmd(k);
        body.push([c.op, c.n]);
        k = c.next;
      }
    }
    i = end;
  }
  return body;
}
const calls = b => b.filter(([op]) => [0x13,0x14,0x15].includes(op));
assert.deepEqual(calls(lastBody(dummy)), [[0x13,1],[0x14,0],[0x14,1]]);
for (const [b, callList] of [[nested, [[0x14,1],[0x14,1]]], [shared, [[0x15,1],[0x14,2]]]]) {
  const body = lastBody(b);
  assert.deepEqual(calls(body), callList);
  for (const op of [0x17,0x1b]) assert.ok(body.some(([c]) => c === op), "missing conversion/unfold");
}
assert.deepEqual(lastBody(shared).slice(-4), [[0x12,6],[0x12,6],[0x14,2],[0,0]]);

// Only A's dependency mask changes. The specification makes exactly the same
// change. An identity proof of that widened statement is accepted independently.
const broaden = s => s.replace("(A: wff u)", "(A: wff u _v)");
const wideSpec = save("wide.mm0", broaden(text));
const simple = broaden(source).replace("'(!! relay u _v (!! relay u _v h))", "'h");
success(oracle(wideSpec, compileSource(save("wide.mm1", simple), "wide-control")));
assert.notEqual(oracle(wideSpec, nested).status, 0, "source verifier must check the specification");
const forbidden = readFileSync(nested);
const record = forbidden.readUInt32LE(20) + 2 * 8;
const argA = forbidden.readUInt32LE(record + 4) + 2 * 8;
assert.equal(forbidden[argA], 1);
forbidden[argA] = 3;
const dv = save("dv.mmb", forbidden);
const rejection = oracle(wideSpec, dv);
assert.notEqual(rejection.status, 0);
assert.match(rejection.stderr + rejection.stdout, /Thm 1\s+disjoint variable violation/i);

const prov = c => app("Pr", c);
const point = x => prov(app("atom", x));
const dummyFields = [
  ["W", u0], ["Pr", arrow("W",u0)], ["D", u0], ["atom", arrow("D","W")], ["truth","W"],
  ["point", pi([["x","D"]], point("x"))],
  ["discharge", pi([["x","D"]], arrow(point("x"), prov("truth")))], ["d","D"],
];
const dummyK = encode(pi(dummyFields, prov("truth")));
const dummyTerm = encode(lam(dummyFields, app("discharge","d",app("point","d"))));
const nullaryFields = [
  ["W", u0], ["Pr", arrow("W", u0)], ["goal", "W"],
  ["before", prov("goal")], ["later", prov("goal")],
];
const nullaryK = encode(pi(nullaryFields, prov("goal")));
const earlyTerm = encode(lam(nullaryFields, "before"));

const formula = x => app("mix", app("A",x), app("atom",x));
const stepArgs = [["x","D"],["y","D"],["C",arrow("D","W")],["h",prov(app("C","x"))]];
const schema = [["D",u0], ["W",u0], ["Pr",arrow("W",u1)], ["atom",arrow("D","W")],
  ["mix",arrow("W",arrow("W","W"))], ["step",pi(stepArgs,prov(app("C","x")))], ["d","D"]];
const fields = [...schema, ["u","D"],["v","D"],["A",arrow("D","W")],["h",prov(formula("u"))]];
const mark = lam([["a","W"]],"a");
const K = encode(pi(fields, prov(app(mark,formula("u")))));
const wrongK = encode(pi(fields, prov(app(mark,formula("v")))));
const direct = encode(lam(fields, app("step","u","v",lam([["z","D"]],formula("z")),"h")));

const stock = await WebAssembly.compile(readFileSync(join(build,"checker.wasm")));
async function check(term, type, verdict) {
  const { exports: checker } = await WebAssembly.instantiate(stock);
  const bytes = Buffer.concat([term,type]);
  const pos = checker.prepare(bytes.length);
  assert.notEqual(pos, 0);
  new Uint8Array(checker.memory.buffer, pos, bytes.length).set(bytes);
  assert.equal(checker.check(), verdict);
}
await check(dummyTerm, dummyK, 1);
await check(direct, K, 1);
await check(direct, wrongK, 0);
console.log("Binding calls: source proofs, matched DV control and independent PTS classifiers checked.", work);

// Each let has the wire form (λ local : type . body) value. Walk its body to
// check that even two uses of relay bind its implementation only once.
function termEnd(bytes, i) {
  switch (bytes[i]) {
    case 0: { let k = i + 1; while (bytes[k] === 1) k++; assert.equal(bytes[k],0); return k + 1; }
    case 1: return i + 5;
    case 2: case 3: case 4: return termEnd(bytes, termEnd(bytes, i + 1));
    default: assert.fail("unknown term tag at " + i);
  }
}
function checkPrefix(term, count) {
  let i = 0;
  for (const _ of schema) {
    assert.equal(term[i], 3, "ambient lambda");
    i = termEnd(term, i + 1);
  }
  for (let n = 0; n < count; n++) {
    assert.equal(term[i], 2, "local application");
    assert.equal(term[i + 1], 3, "local definition");
    i = termEnd(term, i + 2);
  }
  assert.equal(term[i], 3, "selected theorem parameters follow reachable lets");
}
for (const [label, s, b, name, type, lets] of [
  ["dummy",dummySpec,dummy,"with_dummy",dummyK,0], ["nested",spec,nested,"routed",K,1],
  ["shared",spec,shared,"routed",K,2], ["public",publicSpec,exported,"routed",K,1],
  ["early",nullarySpec,nullary,"early",nullaryK,0], ["follow",nullarySpec,nullary,"follow",nullaryK,1],
]) {
  let first;
  for (const backend of ["wasm","jvm"]) {
    const out = join(work, label + "-" + backend + ".bin");
    const invoke = (ss, bb, env) => run(process.execPath,[cli,build,ss,bb,name,out,backend,"binding-calls"],undefined,env);
    success(invoke(s,b));
    const bytes = readFileSync(out), end = termEnd(bytes, 0), term = bytes.subarray(0,end);
    assert.deepEqual(bytes.subarray(end), type, label + " literal classifier");
    await check(term,type,1);
    if (name === "with_dummy") assert.deepEqual(term,dummyTerm);
    if (name === "early") assert.deepEqual(term,earlyTerm);
    if (name === "routed") { checkPrefix(term,lets); await check(term,wrongK,0); }
    if (first) assert.deepEqual(bytes,first,label + " backend comparison");
    first = bytes;
    if (label === "nested") {
      assert.notEqual(invoke(wideSpec,dv).status, 0);
      assert.deepEqual(readFileSync(out),bytes);
      assert.notEqual(invoke(wideSpec,b).status, 0, "valid proof at a different public signature");
      assert.deepEqual(readFileSync(out),bytes);
      assert.notEqual(invoke(s,b,{...process.env, MM0C:join(work,"absent-verifier")}).status, 0);
      assert.deepEqual(readFileSync(out),bytes);
    }
  }
}
console.log("Binding calls: both compiler backends passed six original-term checks.");
