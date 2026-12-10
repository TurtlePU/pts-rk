import assert from "node:assert/strict";
import {execFileSync, spawnSync} from "node:child_process";
import {existsSync, mkdirSync, readFileSync, writeFileSync} from "node:fs";
import {fileURLToPath} from "node:url";
import {join} from "node:path";
import {readPackage} from "../../hilbert-reader/read.mjs";
import {app,encode,lam,pi,u0} from "../target.mjs";
import {verifySource,verifyTarget} from "../../verification.mjs";

const [compiler, reader, prev, out] = process.argv.slice(2);
const exe = join(out,"binary-test");
const run = (...args) => execFileSync(exe,args.map(String),{encoding:"utf8"}).trim();
const reference = proof => execFileSync(join(reader,"read"),["--read-export"],{input:proof});
async function compare(spec, proof, expected, pin) {
  const wasm = await readPackage(compiler,reader,spec,proof,"certified",pin,"wasm");
  const jvm = await readPackage(compiler,reader,spec,proof,"certified",undefined,"jvm");
  assert.deepEqual(jvm.words,wasm.words);
  assert.deepEqual(jvm.trace,wasm.trace);
  assert.deepEqual(jvm.pair,wasm.pair);
  assert.deepEqual(wasm.pair,expected);
  assert.deepEqual(reference(proof),expected);
}
const cases = ["K1","S1","K12","P1","UniformI","Shared","U0","U31"];
const base = readFileSync(new URL("../../rocq/theories/CombinatoryLogic-rk/CombinatoryPTS-rk.mm0", import.meta.url));
const dir = name => join(out,name);
function cmd(b,i) {
  const size = [0,1,2,4][b[i] >>> 6];
  return {op:b[i]&63, v:size ? b.readUIntLE(i+1,size) : 0, next:i+1+size};
}
function lastBody(bytes) {
  let i = bytes.readUInt32LE(24);
  for (;;) {
    const {op,v,next} = cmd(bytes,i);
    assert.ok(v >= next-i && i+v <= bytes.length);
    if (op === 6) {
      assert.equal(bytes.length,i+v+5);
      return bytes.subarray(next,i+v);
    }
    i += v;
  }
}
function rejects(i,path) {
  const r = spawnSync(exe,["check",String(i),path],{encoding:"utf8"});
  assert.equal(r.status,1,r.stderr);
  assert.match(r.stderr,/refused/);
}
for (const [i,name] of cases.entries()) {
  const d=dir(name); mkdirSync(d);
  const mmb=join(d,"direct.mmb"), pin=join(d,"expected.bin");
  const order=run("emit",i,mmb), bytes=readFileSync(mmb);
  let spec, expected;
  if (i<5) {
    spec=readFileSync(join(prev,name,"theorem.mm0"));
    expected=readFileSync(join(prev,name,"expected.bin"));
    const upstream=readFileSync(join(prev,name,"theorem.mmb"));
    verifySource(spec,upstream,true);
    const foreignBody=join(d,"upstream.body"), rewritten=join(d,"rewritten.mmb");
    writeFileSync(foreignBody,lastBody(upstream)); run("wrap",i,foreignBody,rewritten);
    verifySource(spec,readFileSync(rewritten),true);
    assert.equal(run("check",i,rewritten),run("check",i,mmb));
    await compare(spec,readFileSync(rewritten),expected);
  } else {
    const rank=[1,0,31][i-5];
    const nat=Array.from({length:rank}).reduce(x=>"(s "+x+")","z");
    spec=Buffer.concat([base,Buffer.from("\ntheorem certified: $ h (u "+nat+") (u z) $;\n")]);
    expected=Buffer.from(rank ? [0,rank,0,0,0] : [0,0,0,0]);
  }
  writeFileSync(join(d,"theorem.mm0"),spec); writeFileSync(pin,expected);
  await compare(spec,bytes,expected,pin);
  assert.ok(run("check",i,mmb));
  if (i===5) assert.equal(order,"2,1,3,4");
  console.log(name+": "+bytes.length+" bytes, "+run("check",i,mmb)+", source rows ["+order+"]");
}
const d=dir("U0"), spec=readFileSync(join(d,"theorem.mm0"));
for (const mode of ["shared","fresh"]) {
  const path=join(d,"pointer-"+mode+".mmb"); run("pointer",mode,path);
  if (mode==="shared") {
    verifySource(spec,readFileSync(path),true); run("check",6,path);
  } else {
    assert.throws(()=>verifySource(spec,readFileSync(path),true),/MM0 rejected/);
    rejects(6,path);
  }
}
const good=readFileSync(join(d,"direct.mmb"));
const wrong=join(d,"wrong-public.mmb");
const body=join(d,"good.body"); writeFileSync(body,lastBody(good));
run("wrap",7,body,wrong); rejects(6,wrong); rejects(7,wrong);
assert.throws(()=>verifySource(readFileSync(join(dir("U31"),"theorem.mm0")),readFileSync(wrong),true),/MM0 rejected/);
for (const [name,mutate] of [
  ["magic",b=>b[0]^=1],["table",b=>b[48]^=1],["prior-declaration",b=>b[b.readUInt32LE(24)+1]^=1],
  ["short-offset",b=>b.writeUInt32LE(5279,24)],["huge-offset",b=>b.writeUInt32LE(0xffffffff,24)],
  ["short-span",b=>b.writeUInt32LE(4,b.readUInt32LE(24)+1874)],
  ["huge-span",b=>b.writeUInt32LE(0xffffffff,b.readUInt32LE(24)+1874)],
  ["opcode",b=>b[b.length-7]=0x1d],["trailer",b=>b[b.length-1]=1]
]) {
  const bad=Buffer.from(good); mutate(bad); const path=join(d,name+".mmb"); writeFileSync(path,bad); rejects(6,path);
}
for (const [name,b] of [["truncated",good.subarray(0,-1)],["extra",Buffer.concat([good,Buffer.from([0])])]]) {
  const path=join(d,name+".mmb"); writeFileSync(path,b); rejects(6,path);
}
console.log("Passed foreign-body replay, public-claim, shared-pointer, table, boundary, opcode and trailer controls.");

const readerCli = fileURLToPath(new URL("../../hilbert-reader/read.mjs",import.meta.url));
const exportCli = fileURLToPath(new URL("../../hilbert-reader/roundtrip.mjs",import.meta.url));
function cli(args,status,pattern,env=process.env) {
  const result = spawnSync(process.execPath,args,{env,timeout:60000});
  assert.equal(result.error,undefined);
  assert.equal(result.status,status,result.stderr.toString());
  if (status !== 0) {
    assert.equal(result.stdout.length,0);
    assert.match(result.stderr.toString(),pattern);
  }
  return result.stdout;
}
const large = join(out,"oversize.bin");
writeFileSync(large,Buffer.alloc(1048577));
for (const backend of ["wasm","jvm"]) {
  const read = (file,pin=[]) => [readerCli,compiler,reader,join(d,"theorem.mm0"),file,"certified",...pin,"--backend",backend];
  const direct = join(d,"direct.mmb");
  assert.deepEqual(cli(read(direct),0),Buffer.from([0,0,0,0]));
  cli(read(direct,[join(dir("U31"),"expected.bin")]),1,/ground Hilbert reader rejected/);
  cli(read(join(d,"truncated.mmb")),1,/MM0 rejected/);
  cli(read(large),2,/too large/i);
  cli(read(direct),2,/timed out/,{...process.env,MM0_VERIFY_TIMEOUT_MS:"1"});
}
const packageDir=join(out,"from-native");
const idPin=join(dir("UniformI"),"expected.bin");
const publish = (pin,dest) => [exportCli,compiler,reader,pin,dest];
cli(publish(idPin,packageDir),0);
assert.deepEqual(readFileSync(join(packageDir,"theorem.mmb")),readFileSync(join(dir("UniformI"),"direct.mmb")));
// Both copies of this classifier domain must retain their beta redex.
const id = lam([["A",u0],["x","A"]],"x");
const redex = app(app(id,u0),u0);
const redexPin = join(out,"redex-domain.bin");
const redexBytes = Buffer.concat([encode(lam([["z",redex]],"z")),encode(pi([["z",redex]],redex))]);
writeFileSync(redexPin,redexBytes);
const redexDir=join(out,"from-redex");
cli(publish(redexPin,redexDir),0);
assert.deepEqual(reference(readFileSync(join(redexDir,"theorem.mmb"))),redexBytes);
// A representable file can exceed the bounded front ends' expression depth.
const high=join(out,"U256"); mkdirSync(high);
const highPin=Buffer.from([0,1,1,0,0,0]), highPath=join(high,"theorem.mmb");
verifyTarget(join(compiler,"checker-bounded.wasm"),highPin);
const highClaim=execFileSync(join(reader,"read"),["--export",highPath],{input:highPin});
const highSpec=Buffer.concat([base,Buffer.from("\ntheorem certified: $ "),highClaim,Buffer.from(" $;\n")]);
writeFileSync(join(high,"theorem.mm0"),highSpec); writeFileSync(join(high,"expected.bin"),highPin);
const highProof=readFileSync(highPath);
verifySource(highSpec,highProof,true);
assert.deepEqual(reference(highProof),highPin);
for (const backend of ["wasm","jvm"]) {
  cli([readerCli,compiler,reader,join(high,"theorem.mm0"),highPath,"certified","--backend",backend],
      1,/unsupported stripped MMB trace/i);
}
const originalSpec=readFileSync(join(packageDir,"theorem.mm0"));
cli(publish(idPin,packageDir),1,/exist/i);
assert.deepEqual(readFileSync(join(packageDir,"theorem.mm0")),originalSpec);
const badNative=join(out,"bad-native.bin");
writeFileSync(badNative,Buffer.from([1,0,0,0,0,0,0])); // free #0 in the empty context
const failed=join(out,"failed-package");
cli(publish(badNative,failed),1,/PTS-rk rejected/);
cli(publish(large,failed),2,/exceeds/i);
assert.ok(!existsSync(failed));
console.log("Eight direct files and five foreign bodies agree at normalized records, expanded traces and native bytes on JVM and Wasm and at the extracted byte reader. Dependent identity exported from the native input. Invalid, pinned, limit and publication controls passed.");
