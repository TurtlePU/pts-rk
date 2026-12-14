import assert from "node:assert/strict";
import {spawnSync} from "node:child_process";
import {mkdirSync,mkdtempSync,readFileSync,writeFileSync} from "node:fs";
import {join,resolve} from "node:path";
import {fileURLToPath} from "node:url";
import {kernel,run} from "../../explicit/tools/run.mjs";
import {resolvePublic,symbolicPublic} from "../explicit/symbolic-public.mjs";
import {compileSymbolic,pinSymbolic,interpretSymbolic} from "../explicit/symbolic.mjs";
import {instantiateSymbolic} from "../explicit/symbolic-model.mjs";
import {app,arrow,encode,pi,u0,u1} from "./target.mjs";
import {erase} from "../explicit/erase.mjs";
import {binaryRows,replay} from "../explicit/nonbinding.mjs";
import {layout,header} from "../explicit/xpr.mjs";
import {encodeNat,readNat} from "../nat.mjs";
import {verifySource} from "../verification.mjs";

const [buildPath,outputPath]=process.argv.slice(2),build=resolve(buildPath);
const dir=outputPath?resolve(outputPath):mkdtempSync(join(build,"symbolic-"));
mkdirSync(dir,{recursive:true});
const here=fileURLToPath(new URL("../",import.meta.url));
const file=n=>join(dir,n),write=(n,s)=>writeFileSync(file(n),s),bytes=n=>readFileSync(file(n));
const checker=await kernel("checker"), java=process.env.JAVA_HOME?join(process.env.JAVA_HOME,"bin/java"):"java";
function cmd(program,args,status=0,input) {
  const x=spawnSync(program,args,{input,timeout:60000});
  if (x.error) throw x.error;
  assert.equal(x.status,status,[program,...args,x.stderr,x.stdout].join(" "));
}
function stock(b,valid=true) {
  if (valid) run(checker,"check",b);
  else assert.throws(()=>run(checker,"check",b),WebAssembly.RuntimeError);
  if (process.env.EXPLICIT_CHECKER_JAR)
    cmd(java,["-jar",process.env.EXPLICIT_CHECKER_JAR,"check"],valid?0:1,b);
}
function mmb(script,strip=true) {
  const n=strip?"proof.mmb":"indexed.mmb";
  cmd(process.env.MM0RS || "mm0-rs",["compile",...(strip?["--strip"]:[]),"-W",script,file(n)]);
  return bytes(n);
}
function compile(publicPath,mmbPath,target,backend="wasm",status=0,name="result") {
  cmd(process.execPath,[join(here,"compile.mjs"),build,publicPath,mmbPath,name,target,backend,"symbolic","explicit"],status);
}
const base="strict sort obj; strict provable sort wff; term f: obj > obj > obj; "+
  "term p: obj > wff; term q: obj > wff; term comb: wff > wff > wff;\n";
const axioms="axiom first (x:obj) (h:$ p x $): $ q x $;\n"+
  "axiom second (x:obj) (h:$ p x $): $ q x $;\n"+
  "axiom merge (x y:obj) (a:$ q x $) (b:$ q y $): $ comb ( q x ) ( q y ) $;\n";
const hidden="theorem hidden (x:obj) (h:$ p x $): $ q x $ = '(second h);\n";
const notation="delimiter $ ( ) [ ] + $; infixl f: $ + $ prec 50; prefix p: $ P $ prec 10; "+
  "prefix q: $ Q $ prec 10; notation comb (x y:wff): wff = ($[$:8) y ($,$:7) x ($]$:7);\n";
function doubling(n,x,pretty) {
  for (let i=0;i<n;++i) x=pretty?"("+x+"+"+x+")":"( f "+x+" "+x+" )";
  return x;
}
function claim(k,pretty) {
  const a=doubling(k,"A",pretty),b=doubling(k,"B",pretty);
  return "theorem result (A B:obj) (l:$ "+(pretty?"P ":"p ")+a+" $) (r:$ "+
    (pretty?"P ":"p ")+b+" $): $ "+(pretty?"[ Q "+b+" , Q "+a+" ]":
    "comb ( q "+a+" ) ( q "+b+" )")+" $";
}
write("base.mm0",base);
write("left.mm0",'import "base.mm0";\n'+axioms);
write("right.mm0",'import "base.mm0";\n'+notation);
const ops=[(x,y)=>x+y,x=>x,x=>x,(x,y)=>[x,y]];
const laws=new Map([[0,()=>assert.fail("Wrong source axiom")],
                    [1,([x],[h])=>[x,h]],[2,(args,ps)=>[args,ps]]]);
function audited(m,b) {
  return compileSymbolic(m,b,({proofWords,declarationWords,proofBytes,declarationBytes})=>{
    assert.ok(proofBytes<=226*proofWords && declarationBytes<=132+193*declarationWords);
  });
}
const report=["fixture\tmmb-bytes\tproof-bytes\tdeclaration-bytes\txpr-bytes\tentries\tmax-statement-bytes"];
for (const k of [0,1,2,4,8,12]) {
  write("spec.mm0",'import "left.mm0";\nimport "right.mm0";\n'+claim(k,true)+";\n");
  write("proof.mm1",base+axioms+hidden+"pub "+claim(k,false)+" = '(merge (hidden l) (hidden r));\n");
  const source=mmb(file("proof.mm1")),pub=resolvePublic(file("spec.mm0"));
  assert.equal(pub.paths.length,4); verifySource(pub.bytes,source,true);
  const model=symbolicPublic(pub.bytes,"result"), b=audited(model,source), es=layout(b);
  const rows=pinSymbolic(symbolicPublic(pub.bytes,"result"),b); stock(b);
  for (const [a,c] of [[2,5],[11,3]]) {
    const x=(2**k)*a,y=(2**k)*c;
    assert.deepEqual(interpretSymbolic(rows,ops,laws,[a,c],["left","right"]),[[x,y],[[x,"left"],[y,"right"]]]);
  }
  const {rows:src,selected}=binaryRows(model,source);
  const last=replay(model,src,selected,source).root;
  assert.equal(last.args[0],last.premises[0].args[0]);
  assert.equal(last.args[1],last.premises[1].args[0]); assert.notEqual(last.args[0],last.args[1]);
  if (k) assert.equal(last.args[0].args[0],last.args[0].args[1]);
  const p=src.reduce((n,r)=>n+(r.kind===2?0:r.proofBytes),0);
  const max=Math.max(...es.map(e=>e.end-e.classifier));
  assert.ok(max<=35 && b.length<=2500+180*k);
  report.push(["doubling-"+k,source.length,p,source.length-p,b.length,es.length,max].join("\t"));
  write("doubling-"+k+".xpr",b);
  if (k!==2) continue;
  const indexed=mmb(file("proof.mm1"),false);
  assert.ok(indexed.readBigUInt64LE(32)>0n);
  for (const backend of ["wasm","jvm"]) {
    compile(file("spec.mm0"),file("indexed.mmb"),file("out.xpr"),backend);
    assert.deepEqual(bytes("out.xpr"),b);
  }
  cmd(process.execPath,[join(here,"check-certificate.mjs"),build,file("out.xpr"),"--public",file("spec.mm0"),"result","symbolic"]);
  compile(file("spec.mm0"),file("proof.mmb"),file("base.mm0"),"wasm",1);
  assert.equal(bytes("base.mm0").toString(),base);
  const tampered=symbolicPublic(Buffer.from(pub.bytes.toString().replace("[ Q ","[ P ")),"result");
  assert.throws(()=>pinSymbolic(tampered,b),/public symbolic statement/);
  assert.throws(()=>pinSymbolic(model,Buffer.concat([b,Buffer.of(0)])),/Trailing XPR7/);
  const literal=instantiateSymbolic(model,b); stock(literal);
  const result=erase(literal).last;
  const inputs=[null,null,x=>x,x=>y=>x+y,x=>x,x=>x,x=>y=>[x,y],
    ()=>assert.fail("Wrong source realizer"),x=>h=>[x,h],x=>y=>a=>b=>[[x,y],[a,b]]];
  for (const [a,c] of [[2,5],[11,3]])
    assert.deepEqual([...inputs,a,c,"left","right"].reduce((f,x)=>f(x),result),
      [[4*a,4*c],[[4*a,"left"],[4*c,"right"]]]);
}
// One private call with both instances already present in the caller's DAG.
const alt=base+"axiom lift (x:obj) (h:$ p x $): $ q x $;\n";
const small="theorem result (A B:obj) (x:$ p A $) (_u:$ p B $) (_v:$ q B $): $ q A $";
write("bad-control.mm0",alt+small+";"); write("bad-control.mm1",alt+"pub "+small+" = '(lift x);");
const sm=symbolicPublic(bytes("bad-control.mm0"),"result"), sb=audited(sm,mmb(file("bad-control.mm1")));
const es=layout(sb), n=es.length, bparts=es.map(e=>sb.subarray(e.start,e.end));
const pos=n-7; // call tag followed by actual, premise, result and three ports
const readField=i=>Number(readNat(bparts[i],1)[0]);
const mark=x=>Buffer.concat([Buffer.of(0),encodeNat(x),Buffer.of(8,0,0)]);
const paramA=readField(pos+1);
const tags=es.map((e,i)=>sb.subarray(e.start,e.end).equals(Buffer.of(0,0,0,0,4,8,0,1))?i:-1).filter(i=>i>=0);
const locals=tags.slice(-6); // A,p A,B,p B,q B,q A in source-hypothesis order
assert.equal(paramA,0); bparts[pos+1]=mark(2);
const forged=()=>Buffer.concat([header,encodeNat(n),...bparts]);
assert.throws(()=>pinSymbolic(sm,forged()),/port classifier/); stock(forged());
function classifierAt(i,a,b) {
  bparts[i]=Buffer.concat([sb.subarray(es[i].start,es[i].classifier),Buffer.of(4,5),encodeNat(a),Buffer.of(5),encodeNat(b)]);
}
classifierAt(n-3,locals[1],locals[3]); classifierAt(n-2,locals[4],locals[5]);
pinSymbolic(sm,forged()); stock(forged(),false); write("wrong-instance.xpr",forged());
// A public proof can supply a different inhabitant of a pinned arrow.
bparts.splice(0,n,...es.map(e=>sb.subarray(e.start,e.end)));
bparts[n-1]=Buffer.concat([Buffer.of(5),encodeNat(n-2),Buffer.of(8),sb.subarray(es[n-1].classifier)]);
stock(forged()); pinSymbolic(sm,forged());
const comp=join(here,"tests/fixtures/composition");
const cm=symbolicPublic(readFileSync(comp+".mm0"),"shared"), cb=audited(cm,mmb(comp+".mm1"));
const cs=pinSymbolic(cm,cb); stock(cb);
assert.ok(cs.some(r=>r.steps.some(p=>p.premises?.length===2 && p.premises[0]===p.premises[1])));
const holds=x=>app("PrW",x), imp=(x,y)=>app("PrF",app("imp",x,y));
const compositionType=encode(pi([
  ["W",u0],["PrW",arrow("W",u0)],["F",u0],["PrF",arrow("F",u1)],["imp",arrow("W",arrow("W","F"))],
  ["mp",pi([["A","W"],["B","W"],["f",imp("A","B")],["x",holds("A")]],holds("B"))],
  ["P","W"],["Q","W"],["R","W"],["p",holds("P")],["pq",imp("P","Q")],["qr",imp("Q","R")]
],holds("R")));
const ordinary=instantiateSymbolic(cm,cb); stock(ordinary);
assert.deepEqual(ordinary.subarray(layout(ordinary).at(-1).classifier),compositionType);
assert.throws(()=>pinSymbolic(symbolicPublic(readFileSync(comp+".mm0"),"two"),cb),/public signature/);
const priv=base+"axiom seed (x:obj): $ p x $; axiom finish (x y:obj) (h:$ p x $): $ q y $;\n";
const theorem="theorem result (A:obj): $ q A $", deep=doubling(8,"A",false);
write("private.mm0",priv+theorem+";");
write("private.mm1",priv+"theorem hidden (A:obj) (h:$ p "+deep+" $): $ q A $ = '(finish h);\n"+
  "pub "+theorem+" = (focus (have 'h $ p "+deep+" $ 'seed) '(hidden h));");
const pm=symbolicPublic(bytes("private.mm0"),"result"), bin=mmb(file("private.mm1"));
verifySource(bytes("private.mm0"),bin,true);
const pr=binaryRows(pm,bin).rows, t=bin.readUInt32LE(20)+8*2;
function opcodes(at) {
  const ops=[];
  for (;;) {
    const b=bin[at++]; at+=[0,1,2,4][b>>>6];
    if (!(b&63)) return ops; ops.push(b&63);
  }
}
const up=opcodes(bin.readUInt32LE(t+4)+8*bin.readUInt32LE(t));
assert.ok(up.includes(0x31) && up.includes(0x32));
const cmds=opcodes(pr.at(-1).begin); assert.ok(cmds.includes(0x11) && cmds.includes(0x12));
const pc=audited(pm,bin), privateRows=pinSymbolic(pm,pc); stock(pc);
assert.ok(privateRows[2].schema.length>privateRows.at(-1).schema.length);
assert.deepEqual(interpretSymbolic(privateRows,ops,new Map([[0,([x])=>x],[1,(xs,hs)=>[xs,hs]]]),[3],[]),
  [[768,3],[768]]);
const sizes=layout(pc), pBytes=pr.reduce((n,r)=>n+(r.kind===2?0:r.proofBytes),0);
report.push(["private-8",bin.length,pBytes,bin.length-pBytes,pc.length,sizes.length,
  Math.max(...sizes.map(e=>e.end-e.classifier))].join("\t"));
const inter="free sort obj; term a:obj; provable sort prop; term pr:obj > prop; coercion pr:obj > prop; "+
  "axiom seed:$ a $; term b:obj; theorem done:$ pr a $";
write("coercion.mm0",inter+";"); write("coercion.mm1",inter.replace("theorem done","pub theorem done")+" = 'seed;");
const im=symbolicPublic(bytes("coercion.mm0"),"done"), ib=mmb(file("coercion.mm1"));
verifySource(bytes("coercion.mm0"),ib,true); const ic=audited(im,ib); pinSymbolic(im,ic); stock(ic);
write("loop.mm0",'import "loop.mm0";'); assert.throws(()=>resolvePublic(file("loop.mm0")),/Circular/);
write("sizes.tsv",report.join("\n")+"\n");
console.log(report.join("\n")+"\nSymbolic verification artifacts in "+dir);
