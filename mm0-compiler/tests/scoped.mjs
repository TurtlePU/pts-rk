import assert from "node:assert/strict";
import {spawnSync} from "node:child_process";
import {mkdirSync,mkdtempSync,readFileSync,writeFileSync} from "node:fs";
import {join,resolve} from "node:path";
import {fileURLToPath} from "node:url";
import {kernel,run} from "../../explicit/tools/run.mjs";
import {symbolicPublic} from "../explicit/symbolic-public.mjs";
import {compileSymbolic,pinSymbolic} from "../explicit/symbolic.mjs";
import {instantiateScoped,interpretScoped} from "../explicit/scoped-model.mjs";
import {descriptor,frame,pack,Scope,unpack} from "../explicit/scope.mjs";
import {layout} from "../explicit/xpr.mjs";
import {encodeNat,readNat} from "../nat.mjs";
import {erase} from "../explicit/erase.mjs";
import {app,arrow,encode,pi,u0} from "./target.mjs";
import {verifySource} from "../verification.mjs";

const [buildPath,outputPath]=process.argv.slice(2), build=resolve(buildPath);
const dir=outputPath?resolve(outputPath):mkdtempSync(join(build,"scoped-"));
mkdirSync(dir,{recursive:true});
const here=fileURLToPath(new URL("../",import.meta.url));
const file=n=>join(dir,n), bytes=n=>readFileSync(file(n));
function write(n,data) { writeFileSync(file(n),data); return file(n); }
function cmd(program,args,status=0,input) {
  const x=spawnSync(program,args,{input,timeout:60000});
  if (x.error) throw x.error;
  assert.equal(x.status,status,[program,...args,x.stderr,x.stdout].join(" "));
  return String(x.stderr)+x.stdout;
}
function mmb(script,n,strip=true) {
  cmd(process.env.MM0RS || "mm0-rs",["compile",...(strip?["--strip"]:[]),"-W",script,file(n)]);
  return bytes(n);
}
const kernelWasm=await kernel("checker");
function stock(b) {
  run(kernelWasm,"check",b);
  if (process.env.EXPLICIT_CHECKER_JAR)
    cmd(process.env.JAVA_HOME?join(process.env.JAVA_HOME,"bin/java"):"java",
        ["-jar",process.env.EXPLICIT_CHECKER_JAR,"check"],0,b);
}
function cli(spec,source,name,target,backend="wasm",status=0) {
  return cmd(process.execPath,[join(here,"compile.mjs"),build,spec,source,name,target,backend,"scoped","explicit"],status);
}
function publicOnly(spec,name,b,status=0) {
  return cmd(process.execPath,[join(here,"check-certificate.mjs"),build,b,"--public",spec,name,"scoped"],status);
}
const base=`sort obj;
strict provable sort wff;
term atom: obj > wff;
term mix: wff > wff > wff;
term all {x:obj} (C:wff x):wff;
term stamp {d:obj} (T:wff):wff d;
axiom box {x _z:obj} (C:wff x) (_h:$ C $): $ all x C $;
axiom pair (A B:wff) (_l:$ A $) (_r:$ B $): $ mix A B $;
axiom tag {d:obj} (T:wff) (_h:$ T $): $ stamp d T $;
axiom untag {d:obj} (T:wff) (_h:$ stamp d T $): $ T $;
`;
const privateLaws=`theorem pass (T:wff) {.d:obj} (h:$ T $): $ T $ = '(!! untag d (!! tag d h));
theorem relay {x _z:obj} (C:wff x) (h:$ C $): $ all x C $ = '(!! box x _z h);
`;
const proof=" = (focus (have 'g '(pass h)) '(pair (!! relay u _z g) (!! relay v _z g)));\n";
const reports=["doublings\tmmb-bytes\tdeclaration-words\tproof-words\tproof-bytes\txpr-bytes\tmax-statement-bytes"];
const algebra={operators:[([x])=>["atom",x],([a,b])=>[a,b],([f])=>f(31),([d,t])=>[d,t]],
  inhabitants:new Map([[0,79]]),abstract:(_,body)=>(...xs)=>body(xs),
  applyFamily:(f,xs)=>xs.length?f(...xs):f,
  laws:new Map([[0,([x,z,c],[h])=>[x,z,c(17),h]],[1,(_,hs)=>hs],
    [2,([d,t],[h])=>["tag",d,t,h]],[3,([d,t],[tag])=>{
      assert.equal(d,79); assert.deepEqual(tag.slice(0,3),["tag",d,t]); return tag[3];
    }]])};
for (const k of [0,1,2,4,8]) {
  let e="( all w ( mix C ( atom w ) ) )";
  for (let j=0;j<k;++j) e="( mix "+e+" "+e+" )";
  const claim="theorem result {u v w _z:obj} (C:wff u v) (h:$ "+e+" $): $ mix ( all u "+e+" ) ( all v "+e+" ) $";
  const spec=write("nested.mm0",base+claim+";\n");
  const script=write("nested.mm1",base+privateLaws+"pub "+claim+proof);
  const src=mmb(script,"nested.mmb");
  verifySource(readFileSync(spec),src,true);
  const parse=()=>symbolicPublic(readFileSync(spec),"result",true);
  let cost;
  const b=compileSymbolic(parse(),src,c=>cost=c), entries=layout(b), rows=pinSymbolic(parse(),b);
  stock(b); write("nested-"+k+".xpr",b);
  assert.ok(cost.proofBytes<=226*cost.proofWords && cost.declarationBytes<=132+193*cost.declarationWords);
  const max=Math.max(...entries.map(e=>e.end-e.classifier));
  assert.ok(max<=35);
  reports.push([k,src.length,cost.declarationWords,cost.proofWords,cost.proofBytes,b.length,max].join("\t"));
  const [hyp,pass,left,right,pair]=rows.at(-1).steps;
  assert.equal(pass.args[0],hyp.goal); assert.equal(left.args[2],right.args[2]);
  assert.equal(left.args[2],pass.args[0]); assert.notEqual(left.args[0],right.args[0]);
  assert.deepEqual(left.premises,[1]); assert.deepEqual(right.premises,[1]); assert.deepEqual(pair.premises,[2,3]);
  const m=parse();
  for (const [u,v] of [[2,5],[29,3]]) {
    const body=(x,y)=>["C",x,y];
    const when=(x,y)=>{ let tree=[body(x,y),["atom",31]];
      for(let j=0;j<k;++j) tree=[tree,tree]; return tree; };
    const h={observed:"h"};
    assert.deepEqual(interpretScoped(m,rows,algebra,[u,v,7,11,body],[h]),
      [[u,11,when(17,v),h],[v,11,when(u,17),h]]);
  }
  if (k) continue;
  const literal=instantiateScoped(m,b); stock(literal);
  const C=x=>y=>["C",x,y], h={observed:"h"};
  const modelArgs=[{}, {}, ()=>{}, x=>["atom",x], x=>y=>[x,y], f=>f(31), d=>t=>[d,t],
    x=>z=>c=>h=>[x,z,c(17),h], _=>_=>l=>r=>[l,r], d=>t=>h=>["tag",d,t,h],
    d=>t=>tag=>{assert.deepEqual(tag.slice(0,3),["tag",d,t]); return tag[3];}, 79,2,5,7,11,C,h];
  assert.deepEqual(modelArgs.reduce((f,x)=>f(x),erase(literal).last),
    interpretScoped(m,rows,algebra,[2,5,7,11,(x,y)=>C(x)(y)],[h]));
  assert.throws(()=>interpretScoped(m,rows,{...algebra,inhabitants:new Map()},[2,5,7,11,()=>0],["h"]),/inhabitant/);
  mmb(script,"indexed.mmb",false);
  cli(spec,file("indexed.mmb"),"result",file("indexed.xpr"));
  assert.deepEqual(bytes("indexed.xpr"),b);
  if (process.env.EXPLICIT_CHECKER_JAR) {
    cli(spec,file("nested.mmb"),"result",file("jvm.xpr"),"jvm"); assert.deepEqual(bytes("jvm.xpr"),b);
  }
  publicOnly(spec,"result",file("nested-0.xpr"));
  // The widened public statement admits a proof using box with another
  // excluded name; this particular invocation of relay would capture _z.
  const widen=s=>s.replace("C:wff u v","C:wff u v _z");
  const wide=write("capture.mm0",widen(readFileSync(spec,"utf8")));
  const goodClaim=widen(claim).replace("(h:$","{.f:obj} (h:$");
  const goodSrc=mmb(write("wide-valid.mm1",base+privateLaws+"pub "+goodClaim+
    proof.replaceAll("_z g","f g")),"wide-valid.mmb");
  verifySource(readFileSync(wide),goodSrc,true);
  const control=symbolicPublic(readFileSync(wide),"result",true);
  const allowed=compileSymbolic(control,goodSrc); stock(allowed);
  publicOnly(wide,"result",write("wide-valid.xpr",allowed));
  const bad=Buffer.from(src),tab=bad.readUInt32LE(20), desc=bad.readUInt32LE(tab+6*8+4)+4*8;
  assert.equal(bad[desc],3); bad[desc]=11;
  assert.match(cmd(process.env.MM0C || "mm0-c",[write("capture.mmb",bad)],255,readFileSync(wide)),/disjoint variable violation/i);
  const wideModel=symbolicPublic(readFileSync(wide),"result",true);
  assert.throws(()=>compileSymbolic(wideModel,bad),/fresh|Disjoint/);
  cli(wide,file("capture.mmb"),"result",file("rejected.xpr"),"wasm",1);
  // Change exactly one field, preserving all the ordinary PTS derivations.
  // Source-independent pinning must catch this even after stock checking.
  const field=entries.filter(e=>b[e.start]===0 && b[e.start+1]!==0 &&
    readNat(b,e.start+1)[0]===pack(descriptor(1,3n)));
  assert.equal(field.length,1);
  const forged=Buffer.from(b), at=field[0].start+1, mask=encodeNat(pack(descriptor(1,11n)));
  assert.equal(readNat(b,at)[1]-at,mask.length); mask.copy(forged,at); stock(forged);
  assert.throws(()=>pinSymbolic(wideModel,forged),/fresh|Disjoint/);
  assert.match(publicOnly(wide,"result",write("capture.xpr",forged),1),/fresh|Disjoint/i);
  const reserved=Buffer.from(src); reserved[desc+6]|=128;
  assert.throws(()=>compileSymbolic(parse(),reserved),/reserved/i);
}
// Independent ordinary PTS classifier and proof of the public dummy example.
const path=join(here,"tests/fixtures/dummy"),src=mmb(path+".mm1","dummy.mmb");
const dm=symbolicPublic(readFileSync(path+".mm0"),"with_dummy",true);
const dummy=compileSymbolic(dm,src);
write("dummy.xpr",dummy); stock(dummy); publicOnly(path+".mm0","with_dummy",file("dummy.xpr"));
const piProof=x=>app("Pr",x), atom=x=>piProof(app("atom",x));
const fields=[["W",u0],["Pr",arrow("W",u0)],["D",u0],["atom",arrow("D","W")],["truth","W"],
  ["point",pi([["x","D"]],atom("x"))],["discharge",pi([["x","D"]],arrow(atom("x"),piProof("truth")))],["d","D"]];
const literal=instantiateScoped(dm,dummy), last=layout(literal).at(-1);
stock(literal); assert.deepEqual(literal.subarray(last.classifier,last.end),encode(pi(fields,piProof("truth"))));
const meanings=[{},()=>0,{},x=>x,0,x=>["point",x],x=>h=>["discharge",x,h],"given"];
assert.deepEqual(meanings.reduce((f,x)=>f(x),erase(literal).last),["discharge","given",["point","given"]]);

// Two constructor binder positions may take the same atom. The innermost
// position supplies its value. This differs from a theorem's freshness rule.
const aliasBase="sort obj; strict provable sort wff; term two {x y:obj} (T:wff x y):wff; "+
  "axiom observe (T:wff) (_h:$ T $): $ T $;\n";
const aliasClaim="theorem alias {a:obj} (C:wff a) (h:$ two a a C $): $ two a a C $";
const aliasSpec=write("alias.mm0",aliasBase+aliasClaim+";\n");
const aliasSrc=mmb(write("alias.mm1",aliasBase+"pub "+aliasClaim+" = '(observe h);\n"),"alias.mmb");
verifySource(readFileSync(aliasSpec),aliasSrc,true);
const am=symbolicPublic(readFileSync(aliasSpec),"alias",true), ab=compileSymbolic(am,aliasSrc);
stock(ab); stock(instantiateScoped(am,ab));
assert.deepEqual(interpretScoped(am,pinSymbolic(am,ab),{...algebra,operators:[([f])=>f(13,17)],
  laws:new Map([[0,([t],[h])=>[t,h]]])},[2,x=>x],["h"]),[17,"h"]);

// The highest actual dependency bit survives a full public/binary/XPR round trip.
const names=Array.from({length:55},(_,i)=>"_x"+i).join(" ");
const highBase="sort obj; strict provable sort wff;\n";
const highClaim="theorem high {"+names+":obj} (T:wff _x54) (h:$ T $): $ T $";
const highSpec=write("high.mm0",highBase+highClaim+";\n");
const highSrc=mmb(write("high.mm1",highBase+"pub "+highClaim+" = 'h;\n"),"high.mmb");
const highModel=symbolicPublic(readFileSync(highSpec),"high",true);
verifySource(readFileSync(highSpec),highSrc,true);
const high=compileSymbolic(highModel,highSrc), hi=1n<<54n;
stock(high); publicOnly(highSpec,"high",write("high.xpr",high));
const formals=pinSymbolic(highModel,high).at(-1).formals;
assert.deepEqual(formals.at(-1),descriptor(1,hi)); assert.deepEqual(unpack(pack(formals.at(-1))),formals.at(-1));
assert.throws(()=>new Scope(highModel,formals).dummy(0),/exhausted/);
const scope=new Scope(highModel,[]), a=scope.dummy(0), b=scope.dummy(0);
assert.notEqual(a,b); assert.throws(()=>scope.publicExpression(a),/escaped/);
assert.throws(()=>scope.dummy(1),/sort/);
assert.throws(()=>new Scope({...highModel,sorts:[8]},[]).dummy(0),/sort/); assert.throws(()=>frame([8],[descriptor(0,2n,true)]),/bound/);
scope.theorem([descriptor(0,1n,true),descriptor(0,2n,true)],[a,b]);
assert.throws(()=>scope.theorem([descriptor(0,1n,true),descriptor(0,2n,true)],[a,a]),/fresh/);
assert.throws(()=>scope.theorem([descriptor(0),descriptor(0,1n,true)],[a,a]),/fresh/);
// Compare the executable guard with the order-independent MM0 condition,
// including a later bound argument following a regular argument.
const indices=(mask,n)=>Array.from({length:n},(_,i)=>i).filter(i=>mask&(1n<<BigInt(i)));
const sets=Array.from({length:8},(_,n)=>BigInt(n)), vectors=[];
function vector(n,operands) {
  const d=operands.map(([j,m])=>descriptor(0,j==="a"?0n:m,j==="a"));
  let bit=1n;
  for (const x of d) if (x.atom) { x.mask=bit; bit<<=1n; }
  const ambient=Array.from({length:n},(_,i)=>descriptor(0,1n<<BigInt(i),true));
  const names=operands.filter(x=>x[0]==="a").map(x=>x[1]);
  const reg=operands.filter(x=>x[0]==="r");
  const want=new Set(names).size===names.length && reg.every(([,m,v])=>
    names.every((a,j)=>!(v&(1n<<BigInt(a))) || (m&(1n<<BigInt(j)))));
  const caller=new Scope(highModel,[...ambient,...reg.map(x=>descriptor(0,x[2]))]);
  let next=n;
  const args=operands.map(x=>highModel.expr.parameter(x[0]==="a"?x[1]:next++));
  if (want) caller.theorem(d,args); else assert.throws(()=>caller.theorem(d,args),/fresh|Disjoint/);
  const text=operands.map(([kind,m,v])=>kind==="a"?"a:"+m:"r:"+indices(m,n)+":"+indices(v,n)).join(";");
  vectors.push(String(want)+" "+text);
}
for (const a of [0,1,2]) for (const b of [0,1,2]) for (const m of [0n,1n])
  for (const x of sets) for (const u of sets.slice(0,4)) for (const y of sets)
    vector(3,[["a",a],["r",m,x],["a",b],["r",u,y]]);
for (const m of [0n,hi]) vector(55,[...Array.from({length:55},(_,i)=>["a",i]),["r",m,hi]]);
write("masks.txt",vectors.join("\n")+"\n");
write("sizes.tsv",reports.join("\n")+"\n");
console.log(reports.join("\n"));
console.log("Shared open actuals, private calls, freshness forgery, declared dummy witness and bit 54 passed.");
