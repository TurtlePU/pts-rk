import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { readFile } from 'node:fs/promises';
import { join, resolve, sep } from 'node:path';
import { pathToFileURL } from 'node:url';
import { spawnSync } from 'node:child_process';
import { kernel, run } from '../tools/run.mjs';

const build = resolve(process.argv[2] ?? '_build/kernels');
const location = pathToFileURL(build + sep);
const checker = await kernel('checker', location);
const elaborator = await kernel('elaborator', location);
const pageBytes = 64 * 1024;
const pageWords = pageBytes / BigInt64Array.BYTES_PER_ELEMENT;
for (const module of [checker, elaborator]) {
  const initial = module.memory.buffer;
  assert.equal(initial.byteLength, pageBytes);
  module.ensure(pageWords);
  assert.equal(module.memory.buffer, initial);
  new Uint8Array(initial)[0] = 123;
  module.ensure(pageWords + 1);
  assert.equal(module.memory.buffer.byteLength, 2 * pageBytes);
  assert.equal(new Uint8Array(module.memory.buffer)[0], 123);
  assert.throws(() => module.ensure(-1), WebAssembly.RuntimeError);
  assert.equal(module.resource.value, 1);
}
const jar = join(build, 'kernels.jar');
const nativeChecker = process.env.NORM_CHECKER_WASM &&
  (await WebAssembly.instantiate(await readFile(process.env.NORM_CHECKER_WASM))).instance.exports;
const toy = (k, ...args) => [k,...args];
const u = (n=0) => toy(0,n), v = n => toy(1,n), ap = (a,b) => toy(2,a,b);
const lam = (a,b) => toy(3,a,b), pi = (a,b) => toy(4,a,b);
const global = n => toy(5,n), use = (n,a) => toy(7,n,a);
const asLam = (a,B,b) => toy(3,a,B,b);
const cast = (left,right,d,e) => toy(6,left,right,d,e);
const sha = bytes => createHash('sha256').update(bytes).digest('hex');
function nat(value) {
  let n = BigInt(value);
  assert.ok(n >= 0n && n < 1n << 63n);
  let length = 1, bits = 7n;
  while (n >> bits) { bits += BigInt(8 * length - 1); length *= 2; }
  const bytes = Buffer.alloc(length);
  for (let i = length; i; --i) {
    const marked = (i & (i - 1)) === 0;
    bytes[i-1] = Number(n & (marked ? 127n : 255n)) | (marked && i < length ? 128 : 0);
    n >>= marked ? 7n : 8n;
  }
  return bytes;
}
function native([tag,a,b]) {
  if (tag === 0) return [tag,...nat(a)];
  if (tag === 1) return [tag,...nat(a)];
  return [tag,...native(a),...native(b)];
}
const pair = (a,b) => Buffer.from([...native(a),...native(b)]);
const title = 'Explicit PTSrk Proof Certificate v7';
const header = Buffer.from(title + '\n', 'ascii');
function file(entries) {
  const w = [];
  function field(value) { w.push(...nat(value)); }
  w.push(...header);
  field(entries.length);
  function raw([tag,a,b]) {
    w.push(tag);
    if (tag >= 2 && tag <= 4) { raw(a); raw(b); } else field(a);
  }
  function path([start,...steps]) {
    raw(start);
    for (const [mark,result] of steps) { w.push(1); field(mark); raw(result); }
    w.push(0);
  }
  function put(p) {
    const [tag,a,b,c,d] = p;
    switch (tag) {
      case 2: put(c); put(d); w.push(tag); raw(a); raw(b); break;
      case 3: put(a); put(c); w.push(tag); raw(b); break;
      case 4: put(a); put(b); w.push(tag); break;
      case 6: put(d); put(c); w.push(tag); path(a); path(b); break;
      case 7: put(b); w.push(tag); field(a); break;
      default: raw(p);
    }
  }
  for (const [type,proof] of entries) { put(proof); w.push(8); raw(type); }
  return Buffer.from(w);
}

// Independent decoder strips the proof decorations and encodes literal ranks
// back to their native digits. The final cursor must reach EOF.
function inspect(bytes) {
  let i = 0, casts = 0, contractions = 0;
  function nat() {
    let n = 0n;
    for (let pos = 1; pos <= 16; ++pos) {
      const b = bytes[i++], boundary = (pos & (pos - 1)) === 0;
      n = (n << (boundary ? 7n : 8n)) | BigInt(boundary ? b & 127 : b);
      if (boundary && b < 128) return n;
    }
    throw new RangeError("Nat overflow");
  }
  assert.deepEqual(bytes.subarray(0, header.length), header);
  i = header.length;
  assert.equal(nat(),1n);
  function raw(tag=bytes[i++]) {
    if (tag === 0) return u(nat());
    if (tag === 1) return v(Number(nat()));
    assert.ok(tag >= 2 && tag <= 4);
    return toy(tag,raw(),raw());
  }
  function path() {
    raw();
    while (bytes[i++]) { contractions++; nat(); raw(); }
  }
  const terms=[];
  function pop() { assert.ok(terms.length); return terms.pop(); }
  for (let tag; (tag=bytes[i++]) !== 8;) {
    if (tag < 2) { terms.push(raw(tag)); continue; }
    const right=pop(), left=pop();
    switch (tag) {
      case 2: raw(); raw(); break;
      case 3: raw(); break;
      case 4: break;
      case 6: casts++; path(); path(); terms.push(left); continue;
      default: assert.fail('Unexpected proof opcode in elaborated judgment');
    }
    terms.push(toy(tag,left,right));
  }
  const subject=pop(), type=raw();
  assert.equal(terms.length,0);
  assert.equal(i,bytes.length);
  return {native:pair(subject,type),casts,contractions};
}
let cases=0;
async function both(name,bytes,accept,nativeAccept=accept) {
  cases++;
  const unit = name === 'check' ? checker : elaborator;
  if (name === 'elaborate' && nativeChecker) {
    nativeChecker.prepare(bytes.length);
    new Uint8Array(nativeChecker.memory.buffer).set(bytes,64);
    assert.equal(nativeChecker.check(),Number(nativeAccept));
  }
  let result;
  if (accept) result = run(unit,name,bytes);
  else {
    assert.throws(() => run(unit,name,bytes),WebAssembly.RuntimeError);
    assert.equal(unit.resource.value,0);
  }
  const cli=spawnSync('java',['-jar',jar,name],{input:bytes});
  assert.equal(cli.status,accept?0:1,cli.stderr.toString());
  if (name === 'elaborate') {
    if (accept) assert.deepEqual(cli.stdout, result);
    else assert.throws(() => run(checker, 'check', cli.stdout), WebAssembly.RuntimeError);
  }
  return result;
}
async function ordinary(input) {
  const xpr=await both('elaborate',input,true);
  await both('check',xpr,true);
  const erasure=inspect(xpr);
  assert.deepEqual(erasure.native,input);
  return {xpr,...erasure};
}
const U=u(), X=v(0), id=lam(U,X), idType=pi(U,U);
for (const [t,T] of [
  [U,U], [id,idType], [ap(id,u(10)),U], [pi(U,X),u(1)],
  [lam(u(255),pi(X,U)),pi(u(255),u(256))],
  [lam(u((2n**53n+1n)),pi(X,U)),pi(u((2n**53n+1n)),u((2n**53n+1n)+1n))],
  [lam(U,lam(X,X)),pi(U,ap(lam(U,pi(X,v(1))),X))],
  [ap(ap(lam(idType,lam(U,ap(v(1),X))),id),u(7)),U],
  [ap(lam(U,lam(X,X)),ap(id,U)),idType],
]) await ordinary(pair(t,T));

const hiddenProduct = ap(lam(U,idType),U);
assert.ok((await ordinary(pair(lam(hiddenProduct,lam(U,ap(v(1),X))),
                              pi(hiddenProduct,pi(U,U))))).casts > 0);
const hiddenSort = ap(id,U);
assert.ok((await ordinary(pair(lam(hiddenSort,lam(X,X)),pi(hiddenSort,pi(X,v(1)))))).casts > 0);
const samples = new URL('../examples/',import.meta.url);
const original = await readFile(new URL('consistency.bin',samples));
assert.equal(sha(original),'2e708a02bb81c4ca80b1e2dd6d7acd55006f166b09f3138221f917b9290c1e17');
const witness = await ordinary(original);
assert.deepEqual(witness.xpr,await readFile(new URL('consistency.xpr',samples)));
console.log('Consistency witness:',witness.xpr.length,'bytes,',witness.casts,'casts,',witness.contractions,'marked steps');

for (const bad of [pair(X,U),pair(U,u(1)),pair(ap(U,U),U),pair(ap(id,ap(U,U)),U),
  pair(lam(U,ap(X,X)),idType),Buffer.from([0,255]),Buffer.from([255]),
  Buffer.concat([original.subarray(0,641),Buffer.from(native(U))]),
  Buffer.concat([original,Buffer.alloc(1)]),pair(U,ap(U,U))]) await both('elaborate',bad,false);

const idEntry=[idType,asLam(U,U,X)];
await both('check',file([]),true);
await both('check',file([idEntry,[U,use(0,U)],[idType,global(0)],[U,global(1)]]),true);
// Keep product statements alive across arena scratch reuse and two table doublings.
const savedProducts = Array.from({length: 40}, () => idEntry);
await both('check',file([...savedProducts, [U,use(0,U)], [U,use(37,U)]]),true);
// A global may occur in the next entry's literal classifier and lambda domain.
const idAtGlobal = i => [pi(global(i),global(i)),asLam(global(i),global(i),X)];
await both('check',file([[U,U],idAtGlobal(0)]),true);
await both('check',file([[U,U],idAtGlobal(1)]),false);
const dependentType=pi(U,pi(X,v(1)));
await both('check',file([[dependentType,asLam(U,pi(X,v(1)),asLam(X,v(1),X))],
  [pi(U,U),use(0,U)],[U,use(1,U)]]),true);

const dep = asLam(U,pi(X,v(1)),asLam(X,v(1),X));
const applied = toy(2,U,pi(X,v(1)),dep,X);
const underBinder = result => file([[pi(U,result),asLam(U,result,applied)]]);
await both('check',underBinder(pi(X,v(1))),true);
await both('check',underBinder(pi(X,X)),false);

// Both paths contract. On the right the first marked step lies in a lambda annotation.
const beta=ap(id,U), delta=lam(beta,U), complex=ap(delta,U);
const betaProof=toy(2,U,U,asLam(U,U,X),U);
const deltaProof=asLam(betaProof,U,U);
const decorated=toy(2,beta,U,deltaProof,cast([U],[beta,[0,U]],betaProof,U));
const base=cast([U],[beta,[0,U]],betaProof,U); // U now has the literal type beta
const castFile=(mark,mid) => file([[complex,cast([beta,[0,U]],
  [complex,[mark,mid],[0,U]],decorated,base)]]);
await both('check',castFile(2,ap(lam(U,U),U)),true);
await both('check',castFile(1,ap(lam(U,U),U)),false);
await both('check',castFile(2,ap(lam(u(1),U),U)),false);
for (const entries of [
  [[U,global(0)]], [[U,use(1,U)],idEntry], [[U,U],[U,use(0,U)]],
  [idEntry,[u(1),use(0,U)]], [[U,X]], [[idType,asLam(U,u(1),X)]],
  [[U,cast([U],[u(1)],u(1),U)]], [[U,cast([U],[U],u(1),U)]],
  [[U,toy(2,U,U,asLam(U,U,X),asLam(U,U,X))]],
]) await both('check',file(entries),false);
// These adjacent ranks collapse to one Number. Compare their literal 64-bit words.
const largest = (1n << 63n) - 1n;
function higherProduct(rank, target) {
  return [[pi(u(rank),u(target)),asLam(u(rank),u(target),pi(X,U))]];
}
for (const rank of [1n << 32n, 1n << 53n, largest - 1n]) {
  await both('check',file(higherProduct(rank,rank+1n)),true);
  await both('check',file(higherProduct(rank,rank)),false);
}
await ordinary(pair(u(largest),U));
await both('check',file(higherProduct(largest,0)),false);
// Under X : U_max, the domain Π(_:X).U₀ has rank 2⁶³. Its identity uses only encodable annotations.
const domainAt = index => pi(v(index),U);
const identityAt = domain => pair(lam(u(largest),lam(domain(0),X)),
                                  pi(u(largest),pi(domain(0),domain(1))));
await ordinary(identityAt(domainAt));
// A rank of 2⁶³ in the codomain must win over the domain's successor 1.
const wideBody = pi(U,domainAt(1));
await both('check',file([[pi(u(largest),u(1)),asLam(u(largest),u(1),wideBody)]]),false);
await both('elaborate',pair(lam(u(largest),wideBody),pi(u(largest),u(1))),false);
// This equivalent domain forces the elaborator to write U_(2⁶³) as a lambda body annotation.
await both('elaborate',identityAt(index => ap(lam(U,domainAt(index+1)),U)),false,true);
assert.throws(() => pair(u(largest + 1n), U));
for (let size = 1; size < 9; size++) await both('elaborate',Buffer.from(native(u(32768))).subarray(0,size),false);
// A rank proof can leave the pipe before its eventual classifier is available.
const sortPrefix = Buffer.concat([header,Buffer.from('0100','hex')]);
const finishAtU = Buffer.from('080000','hex');
function universeAtU(hex) { return Buffer.concat([sortPrefix,Buffer.from(hex,'hex'),finishAtU]); }
for (const [value,hex] of [
  [0n,'00'],
  [127n,'7f'],
  [128n,'8100'],
  [16383n,'ff7f'],
  [16384n,'80808000'],
  [536870911n,'ffffff7f'],
  [536870912n,'8080008040000000'],
  [1152921504606846975n,'ffffffffffffff7f'],
  [1152921504606846976n,'80800080000000802000000000000000'],
  [81985529216486895n,'898d15cf13579b6f'],
  [9223372036854775807n,'8080008000000080ffffffffffffff7f'],
]) {
  const {xpr} = await ordinary(pair(u(value),U));
  assert.deepEqual(xpr,universeAtU(hex));
}
const small=file([[U,U]]);
assert.deepEqual(small, Buffer.concat([header,Buffer.from('010000080000','hex')]));
await both('check',small,true);
const longRank = universeAtU('80810000');
// Append a target formation, a cast with a marked contraction, END, and the literal target.
// The same U7 proof prefix works whether the requested classifier is U0 or (λx:U0.x) U0.
const common = Buffer.concat([sortPrefix,Buffer.from('07','hex')]);
const castTail = Buffer.from([
  '0000 0100 03 0000',               // the identity lambda
  '0000 02 0000 0000',               // applied to U0, with its product annotations
  '06 0000 00',                         // CAST, source U0, no source steps
  '0203000001000000 01 00 0000 00', // target, contract its root to U0
  '08 0203000001000000',             // END, literal claimed classifier
].join('').replaceAll(' ',''),'hex');
const late = Buffer.concat([common,castTail]);
assert.deepEqual((await ordinary(pair(u(7),beta))).xpr,late);
assert.deepEqual((await ordinary(pair(u(7),U))).xpr,Buffer.concat([common,finishAtU]));
// Nonminimal fields and integer overflow on the 16-byte and 32-byte paths.
for (const bad of ['8000','80800000','80800080000000810000000000000000',
                   '80800080000000800000000000000080'])
  await both('check',universeAtU(bad),false);
for (let size = 0; size < longRank.length; size++) await both('check',longRank.subarray(0,size),false);
for (const legacy of ['58505233010000000015000000000000000000000000220000000000000000000000',
                      '5850523400000001000000000000000000000000000000000000', '585052350001000000000000'])
  await both('check',Buffer.from(legacy,'hex'),false);
const frame = line => Buffer.concat([Buffer.from(line, 'ascii'), small.subarray(header.length)]);
const crlf = frame(title + '\r\n'), cr = frame(title + '\r');
await both('check',crlf,true);
await both('check',cr,false);
await both('check',frame(title + '\r\r\n'),false);
await both('check',Buffer.concat([Buffer.from([0xff,0x0a]),small.subarray(header.length)]),false);
// 0x0a is the high byte of this count. It belongs to the binary body.
const countWithLF = file(Array.from({length: 10}, () => [U,U]));
await both('check',countWithLF,true);
await both('check',Buffer.concat([Buffer.from(title + '\r\n'),countWithLF.subarray(header.length)]),true);
for (const line of [title, title + ' \n', title.replace('v7','v5') + '\n'])
  await both('check',frame(line),false);
for (const [offset, byte] of [[1,255], [1,6], [1,7], [3,128], [4,9], [5,128]]) {
  const malformed=Buffer.from(small);
  malformed[header.length + offset]=byte;
  await both('check',malformed,false);
}
// Proof stacks are private to each entry. END requires exactly one subtree.
for (const body of ['080000','04080000','000004080000','00000000080000',
                    '0000','00000808','000009080000'])
  await both('check',Buffer.concat([header,Buffer.from('01'+body,'hex')]),false);
await both('check',Buffer.concat([header,Buffer.from('020000080000080000','hex')]),false);
// Even whitespace after the last statement is trailing binary data.
for (const suffix of [0,0x09,0x0a,0x0d,0x20,0x85,0xff])
  await both('check',Buffer.concat([small,Buffer.from([suffix])]),false);
await both('check',file([[U,global(0xffffffff)]]),false);
await both('check',file([[U,global(largest)]]),false);

// A long entry count and multiple 64 KiB input pages.
const large = file(Array.from({length:32768}, () => [U,U]));
assert.equal(large.subarray(header.length,header.length+4).toString('hex'),'80810000');
await both('check',large,true);
let source, offset, chunk;
const streaming = await kernel('checker',location, target => {
  const n = Math.min(chunk, target.length, source.length-offset);
  target.set(source.subarray(offset,offset+n));
  offset += n;
  return n;
});
for (const [bytes, maxRead, valid] of [[small,1,true],[late,1,true],[crlf,1,true],[cr,1,false],[longRank,1,true],[longRank.subarray(0,-1),2,false],[large,3,true],[large,65536,true],
                                       [large.subarray(0,-1),7,false],[Buffer.concat([small,Buffer.alloc(1)]),1,false]]) {
  source=bytes; offset=0; chunk=maxRead;
  if (valid) assert.equal(streaming.checkStdin(),1);
  else assert.throws(() => streaming.checkStdin(),WebAssembly.RuntimeError);
}
if (nativeChecker) console.log('Native oracle checked the original normsubst inputs');
console.log(cases,'cross-backend checks passed');
