import assert from "node:assert/strict";
import {spawnSync} from "node:child_process";
import {mkdirSync,mkdtempSync,readFileSync,writeFileSync} from "node:fs";
import {join,resolve} from "node:path";
import {fileURLToPath} from "node:url";
import {kernel,run} from "../../explicit/tools/run.mjs";
import {symbolicPublic} from "../explicit/symbolic-public.mjs";
import {compileConversion,definitionInterpretation,pinConversion} from "../explicit/conversion.mjs";
import {instantiateConversion,openConversion} from "../explicit/conversion-model.mjs";
import {interpretScoped} from "../explicit/scoped-model.mjs";
import {layout} from "../explicit/xpr.mjs";
import {readNat,encodeNat} from "../nat.mjs";
import {replaceLast} from "./mmb-program.mjs";
import {verifySource} from "../verification.mjs";
import {erase} from "../explicit/erase.mjs";

const [buildPath,outputPath]=process.argv.slice(2),build=resolve(buildPath);
const dir=outputPath?resolve(outputPath):mkdtempSync(join(build,"conversion-"));
mkdirSync(dir,{recursive:true});
const here=fileURLToPath(new URL("../",import.meta.url));
const file=n=>join(dir,n),bytes=n=>readFileSync(file(n)),write=(n,v)=>{writeFileSync(file(n),v);return file(n);};
const checker=await kernel("checker");
function cmd(program,args,status=0,input) {
  const x=spawnSync(program,args,{input,timeout:60000});
  if(x.error) throw x.error;
  assert.equal(x.status,status,[program,...args,x.stderr,x.stdout].join(" ")); return x.stdout;
}
function mmb(script,n,strip=true) {
  cmd(process.env.MM0RS || "mm0-rs",["compile",...(strip?["--strip"]:[]),"-W",script,file(n)]); return bytes(n);
}
function stock(b,valid=true) {
  if(valid) run(checker,"check",b); else assert.throws(()=>run(checker,"check",b),WebAssembly.RuntimeError);
  if(process.env.EXPLICIT_CHECKER_JAR)
    cmd(process.env.JAVA_HOME?join(process.env.JAVA_HOME,"bin/java"):"java",
      ["-jar",process.env.EXPLICIT_CHECKER_JAR,"check"],valid?0:1,b);
}
function compile(spec,src,name,out,backend="wasm",model) {
  return cmd(process.execPath,[join(here,"compile.mjs"),build,spec,src,name,out,backend,"conversion","explicit",...(model?[model]:[])]);
}
function recipient(spec,name,b,status=0,model) {
  return cmd(process.execPath,[join(here,"check-certificate.mjs"),build,b,"--public",spec,name,"conversion",...(model?[model]:[])],status);
}
const parse=(spec,name)=>symbolicPublic(readFileSync(spec),name,true,true);

// A stock mm0-rs file supplies the complete public declarations. Assemble the
// last proof so the test chooses the exact ConvCut, ConvSave and Ref schedule.
function schedule(d,b,r) {
  const xs=[],heap=new Map();let count=0,saved=-1;
  const emit=(op,id=0)=>xs.push([op,id]), g=[0],x="x",arg=[1,x],fold=[4,arg];
  let expansion=arg;
  for(let i=0;i<d;++i) expansion=[2,expansion,expansion];
  let left=fold,right=expansion;
  for(let i=0;i<b;++i){left=[3,x,left]; right=[3,x,right];}
  function term(t) {
    if(heap.has(t)) {emit(18,heap.get(t));return;}
    if(t===x) emit(19,0);
    else {for (const child of t.slice(1)) term(child);emit(17,t[0]);}
    heap.set(t,count++);
  }
  term(g);emit(22);const h=count++;
  for(let j=0;j<r;++j) {
    term(left);emit(18,h);term(right);term(right);emit(20,0);emit(23);
    if(!j) {
      emit(28);emit(25);emit(25);
      for(let i=0;i<b;++i){emit(26);emit(24);}
      term(expansion);emit(27);emit(24);emit(30);saved=count++;
    } else emit(18,saved);
    term(left);term(g);emit(20,1);
    if(j){term(g);emit(20,2);}
  }
  return xs;
}
const base="sort obj; strict provable sort wff; term g:wff; term atom:obj > wff; "+
  "term mix:wff > wff > wff; term all {x:obj} (T:wff x):wff;\n";
const axioms="axiom seed (T:wff) (_h:$ g $): $ T $; axiom consume (T:wff) (_h:$ T $): $ g $; "+
  "axiom merge (_l:$ g $) (_r:$ g $): $ g $;\n";
const claim="theorem result (h:$ g $): $ g $";
const sizes=["definition-depth\tbinder-depth\treuses\tMMB-bytes\tD\tP\tdeclaration-bytes\tproof-bytes\tXPR7-bytes\tmax-classifier\tcast-path-bytes\tinline-annotation-bytes"];
for(const d of [0,2,5]) {
  let body="T";for(let i=0;i<d;++i)body="( mix "+body+" "+body+" )";
  const prefix=base+"def wrap (T:wff):wff = $ "+body+" $;\n"+axioms;
  const spec=write("d"+d+".mm0",prefix+claim+";\n");
  const source=mmb(write("d"+d+".mm1",prefix+"pub "+claim+" = 'h;\n"),"base.mmb");
  for(const b of [0,2,7]) for(const r of [1,2,8]) {
    const prog=schedule(d,b,r), stream=replaceLast(source,prog), name="d"+d+"-b"+b+"-r"+r;
    verifySource(readFileSync(spec),stream,true);
    const pub=parse(spec,"result");let cost;
    const cert=compileConversion(pub,stream,undefined,x=>cost=x), entries=layout(cert);
    const st=pinConversion(pub,cert), max=Math.max(...entries.map(e=>e.end-e.classifier));
    stock(cert); write(name+".xpr",cert); write(name+".mmb",stream);
    assert.ok(cost.proofBytes<=198*cost.P && cost.declarationBytes<=92+100*cost.D && max<=35);
    const casts=st.rows.at(-1).steps.filter(p=>p.cast!==undefined);
    assert.equal(casts.length,r);assert.equal(new Set(casts.map(p=>p.goal)).size,1);
    const citations=entries.filter(e=>cert[e.start]===5 && cert[readNat(cert,e.start+1)[1]]===8);
    assert.equal(citations.length,r-1);
    const {model,rows}=openConversion(st);
    const algebra={operators:[()=>3,([x])=>x,([a,b])=>a+b,([f])=>f(7)],inhabitants:new Map([[0,19]]),
      applyFamily:(f,xs)=>xs.length?f(...xs):f,abstract:(_,fn)=>(...xs)=>fn(xs),
      laws:new Map([[0,([t],[p])=>["seed",t,p]],[1,([t],[p])=>{assert.equal(p[1],t);return 1;}],[2,(_,ps)=>ps[0]+ps[1]]])};
    assert.equal(interpretScoped(model,rows,algebra,[],["h"]),r);
    const paths=entries.reduce((n,e)=>n+e.paths,0); assert.equal(paths,0);
    const annotations=entries.reduce((n,e)=>n+e.annotations,0); assert.ok(annotations<=198*cost.P);
    sizes.push([d,b,r,stream.length,cost.D,cost.P,cost.declarationBytes,cost.proofBytes,cert.length,max,paths,annotations].join("\t"));
    if(d===2 && b===2 && r===2) {
      const fileM=write("nested.mmb",stream);compile(spec,fileM,"result",file("cli.xpr"));assert.deepEqual(bytes("cli.xpr"),cert);
      if(process.env.EXPLICIT_CHECKER_JAR){compile(spec,fileM,"result",file("jvm.xpr"),"jvm");assert.deepEqual(bytes("jvm.xpr"),cert);}
      recipient(spec,"result",file(name+".xpr"));
      const ordinary=instantiateConversion(pub,cert);stock(ordinary);
      // Axioms in source order, followed by the declared dummy and hypothesis.
      const vals=[{}, {}, ()=>{},3,x=>x,a=>b=>a+b,f=>f(7),t=>p=>[t,p],t=>p=>{assert.equal(t,p[0]);return 1;},p=>q=>p+q,19,"h"];
      assert.equal(vals.reduce((f,x)=>f(x),erase(ordinary).last),2);
      const change=Buffer.from(cert);
      const cite=citations[0], [idx,end]=readNat(cert,cite.start+1);
      const forged=Buffer.from(cert), m=encodeNat(idx-1n);
      assert.equal(m.length,end-cite.start-1);m.copy(forged,cite.start+1);assert.throws(()=>pinConversion(pub,forged),/citation/);
      // Turn an actual identity into a constant universe while keeping its exact classifier.
      const edge=entries.find(e=>cert[e.start]===5 && cert[readNat(cert,e.start+1)[1]]===1);
      change[readNat(cert,edge.start+1)[1]]=0;
      pinConversion(pub,change);stock(change,false);
      // The public fields for Refl and Symm occupy one byte on both sides.
      const bad=Buffer.from(cert);
      const syms=entries.filter(e=>e.end-e.start===5 && bad[e.start]===0 && bad[e.start+1]===25);
      assert.equal(syms.length,2);bad[syms[0].start+1]=24;
      stock(bad);assert.throws(()=>pinConversion(pub,bad),/Reflexivity/);
      recipient(spec,"result",write("invalid.xpr",bad),1);
      const reversed=prog.slice(), j=reversed.findIndex(([o])=>o===30);
      const keep=prog.slice(); keep.splice(j,0,[31,0]);
      const kept=replaceLast(source,keep);verifySource(readFileSync(spec),kept,true);
      const keptCert=compileConversion(pub,kept);pinConversion(pub,keptCert);stock(keptCert);
      const early=prog.slice(); early.splice(early.findIndex(([o])=>o===28)+1,0,[31,0]);
      const unfinished=replaceLast(source,early);
      cmd(process.env.MM0C || "mm0-c",[write("unfinished.mmb",unfinished)],255,readFileSync(spec));
      assert.throws(()=>compileConversion(pub,unfinished),/Cannot save a pending obligation/);
      const second=reversed.findIndex(([o],i)=>i>j && o===23);reversed.splice(second+1,0,[25,0]);
      const wrongStream=replaceLast(source,reversed);cmd(process.env.MM0C || "mm0-c",[write("reverse.mmb",wrongStream)],255,readFileSync(spec));
      assert.throws(()=>compileConversion(pub,wrongStream),/Saved conversion endpoints/);
    }
  }
}
write("sizes.tsv",sizes.join("\n")+"\n");
for(const [f,name] of [["binding","folded"],["binding-calls","routed"],["local-definitions","scoped"]]) {
  const p=join(here,"tests/fixtures",f), spec=p+".mm0", src=mmb(p+".mm1",f+".mmb");
  verifySource(readFileSync(spec),src,true); const pub=parse(spec,name),cert=compileConversion(pub,src);
  stock(cert); stock(instantiateConversion(pub,cert)); recipient(spec,name,write(f+".xpr",cert));
}
const alias="sort obj; strict provable sort wff; term atom:obj > wff; term all {x:obj} (T:wff x):wff; "+
  "def hide {x:obj} (T:wff):wff = $ all x T $;\n";
const sharp="theorem capture {x:obj} (h:$ hide x ( atom x ) $): $ all x ( atom x ) $";
const cs=write("capture.mm0",alias+sharp+";"),cm=mmb(write("capture.mm1",alias+"pub "+sharp+" = 'h;"),"capture.mmb");
const cp=parse(cs,"capture"),cb=compileConversion(cp,cm);
verifySource(readFileSync(cs),cm,true);stock(cb);stock(instantiateConversion(cp,cb));write("capture.xpr",cb);

// A definition dummy can be renamed to a theorem atom only while it is
// fresh for every actual. Widen A without changing any proof or endpoint.
const blind=base+"def blind {.d:obj} (T:wff):wff = $ all d T $;\n";
const fresh="theorem rename {x y:obj} (A:wff x) (h:$ mix ( atom x ) ( blind A ) $): $ mix ( atom x ) ( all y A ) $";
const freshSpec=write("rename.mm0",blind+fresh+";");
const freshSrc=mmb(write("rename.mm1",blind+"pub "+fresh+" = 'h;"),"rename.mmb");
const freshPub=parse(freshSpec,"rename"), good=compileConversion(freshPub,freshSrc);
verifySource(readFileSync(freshSpec),freshSrc,true);stock(good);stock(instantiateConversion(freshPub,good));
const widened=write("rename-wide.mm0",blind+fresh.replace("A:wff x","A:wff x y")+";");
const widePub=parse(widened,"rename"), bad=Buffer.from(good);
const position=layout(good).findLast(e=>e.end-e.start===6 && good[e.start]===0 && readNat(good,e.start+1)[0]===257n);
assert.ok(position);encodeNat(769).copy(bad,position.start+1);
stock(bad);assert.throws(()=>pinConversion(widePub,bad),/dummy is not fresh/);
const mmbBad=Buffer.from(freshSrc), table=mmbBad.readUInt32LE(20), desc=mmbBad.readUInt32LE(table+4)+16;
assert.equal(mmbBad[desc],1);mmbBad[desc]=3;
cmd(process.env.MM0C || "mm0-c",[write("rename-wide.mmb",mmbBad)],255,readFileSync(widened));
assert.throws(()=>compileConversion(widePub,mmbBad),/dummy is not fresh/);
const constants="strict provable sort wff; term left:wff; term right:wff; ";
const opaque="theorem pick (h:$ published $): $ published $";
const os=write("opaque.mm0",constants+"def published:wff; "+opaque+";");
let first;
for(const choice of ["left","right"]) {
  const program=constants+"local def secret:wff = $ "+choice+" $; abstract def published:wff = $ secret $; pub "+opaque+" = 'h;";
  const src=mmb(write(choice+".mm1",program),choice+".mmb",false), spec=parse(os,"pick");
  verifySource(readFileSync(os),src,true);
  const pin=definitionInterpretation(spec,src);
  const cmdPin=cmd(process.execPath,[join(here,"explicit/definition-interpretation.mjs"),os,file(choice+".mmb"),"pick"]);
  assert.deepEqual(cmdPin,pin);const supplied=write(choice+".defs",pin);
  assert.throws(()=>compileConversion(spec,src),/independently supplied/);
  const cert=compileConversion(spec,src,pin);stock(cert);stock(instantiateConversion(spec,cert,pin));
  compile(os,file(choice+".mmb"),"pick",file(choice+".xpr"),"wasm",supplied);
  assert.deepEqual(bytes(choice+".xpr"),cert);recipient(os,"pick",file(choice+".xpr"),0,supplied);
  if(first){assert.notDeepEqual(first,pin);assert.throws(()=>pinConversion(spec,cert,first),/interpretation differs/);
    recipient(os,"pick",file(choice+".xpr"),1,file("left.defs"));}
  first=pin;
}
recipient(os,"pick",file("left.xpr"),1,file("right.defs"));
console.log("27 definition-size, binder-depth and reuse combinations passed. Both hidden interpretations and the captured-argument macro passed.");
console.log(sizes[1]+"\n"+sizes.at(-1));
