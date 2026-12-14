import assert from "node:assert/strict";
import {spawnSync} from "node:child_process";
import {mkdirSync,mkdtempSync,readFileSync,writeFileSync} from "node:fs";
import {join,resolve} from "node:path";
import {replaceLast} from "./mmb-program.mjs";
import {shiftedUnfoldings} from "./fixtures/cost-families.mjs";
import {symbolicPublic} from "../explicit/symbolic-public.mjs";
import {compileConversion,pinConversion,definitionInterpretation} from "../explicit/conversion.mjs";
import {layout} from "../explicit/xpr.mjs";
import {verifySource,verifyExplicit} from "../verification.mjs";

const [build,out]=process.argv.slice(2),dir=out?resolve(out):mkdtempSync(join(build,"release-"));
mkdirSync(dir,{recursive:true});
function save(name,data) {const path=join(dir,name);writeFileSync(path,data);return path;}
function checked(prog,args,input) {
  const x=spawnSync(prog,args,{input,timeout:60000});
  if(x.error) throw x.error;
  assert.equal(x.status,0,x.stderr+" "+x.stdout);
}
function input(name,decl,statement,proof) {
  const pub=Buffer.from(decl+statement+";"), src=save(name+".mm1",decl+"pub "+statement+" = "+proof+";");
  save(name+".mm0",pub); const mmb=join(dir,name+"-base.mmb");
  checked(process.env.MM0RS || "mm0-rs",["compile","--strip","-W",src,mmb]);
  return [pub,readFileSync(mmb)];
}
function readWord(bytes,i) {
  const n=[0,1,2,4][bytes[i]>>>6];return [bytes[i]&63,n?bytes.readUIntLE(i+1,n):0,i+1+n];
}
function maxStatement(bytes) {
  const rt=bytes.readUInt32LE(20),n=bytes.readUInt32LE(12);let max=1;
  for(let i=0;i<n;++i) {
    const row=rt+8*i, begin=bytes.readUInt32LE(row+4);
    let at=begin+8*bytes.readUInt32LE(row),op;
    do {[op,,at]=readWord(bytes,at);} while(op);
    max=Math.max(max,8+at-begin);
  }
  return max;
}
function maxReplay(bytes) {
  let max=maxStatement(bytes);const ops=bytes.readUInt32LE(16);
  for(let i=0;i<bytes.readUInt32LE(8);++i) {
    const e=ops+8*i;if(!(bytes[e+2]&128)) continue;
    const begin=bytes.readUInt32LE(e+4);let at=begin+8*(1+bytes.readUInt16LE(e)),op;
    do {[op,,at]=readWord(bytes,at);} while(op);
    max=Math.max(max,8+at-begin);
  }
  return max;
}
function check(name,pub,mmb,pin) {
  save(name+".mmb",mmb);save(name+".mm0",pub);
  verifySource(pub,mmb,true);
  const model=symbolicPublic(pub,"result",true,true);let cost;
  const cert=compileConversion(model,mmb,pin,c=>cost=c);
  pinConversion(model,cert,pin);verifyExplicit(cert);
  if(process.env.EXPLICIT_CHECKER_JAR)
    checked(process.env.JAVA_HOME?join(process.env.JAVA_HOME,"bin/java"):"java",["-jar",process.env.EXPLICIT_CHECKER_JAR,"check"],cert);
  save(name+".xpr",cert);
  const entries=layout(cert),largest=Math.max(...entries.map(e=>e.end-e.classifier));
  assert.ok(largest<=35 && cert.length<=112+100*cost.physical+198*cost.P);
  return {mmb:mmb.length,M:maxStatement(mmb),replayM:maxReplay(mmb),xpr:cert.length,largest,...cost};
}
const sort="strict provable sort wff; term g:wff;\n",goal="theorem result (h:$ g $): $ g $";
const rows=[];

// A row of arity l borrows the suffix of length l+1 of the longest row.
// Header and assertion offsets are rebuilt; both MM0 verifiers see the
// original public declarations at their new physical addresses.
function suffixes(bytes,k) {
  const ot=bytes.readUInt32LE(16),rt=bytes.readUInt32LE(20),pt=bytes.readUInt32LE(24);
  const no=bytes.readUInt32LE(8),nr=bytes.readUInt32LE(12),pool=ot+8*no,tail=k+1<no?bytes.readUInt32LE(ot+8*(k+1)+4):rt,newRt=pool+8*(k+1)+rt-tail;
  const first=bytes.readUInt32LE(ot+8+4),skip=rt-newRt;
  assert.ok(skip>0);
  const res=Buffer.concat([bytes.subarray(0,pool),bytes.subarray(first,first+8*(k+1)),bytes.subarray(tail)]);
  res.writeUInt32LE(newRt,20);res.writeUInt32LE(pt-skip,24);
  for(let i=0;i<no;++i) {const n=res.readUInt16LE(ot+8*i);res.writeUInt32LE(i<=k?pool+8*(k-n):bytes.readUInt32LE(ot+8*i+4)-skip,ot+8*i+4);}
  for(let i=0;i<nr;++i) {const p=newRt+8*i+4;res.writeUInt32LE(res.readUInt32LE(p)-skip,p);}
  return res;
}
function proofFirst(b) {
  const ot=b.readUInt32LE(16),rt=b.readUInt32LE(20),pt=b.readUInt32LE(24);
  const proof=b.subarray(pt),pad=(8-proof.length%8)%8,move=proof.length+pad;
  const r=Buffer.concat([b.subarray(0,ot),proof,Buffer.alloc(pad),b.subarray(ot,pt),Buffer.alloc(5)]);
  r.writeUInt32LE(ot,24);r.writeUInt32LE(ot+move,16);r.writeUInt32LE(rt+move,20);
  for(const [table,count] of [[ot,b.readUInt32LE(8)],[rt,b.readUInt32LE(12)]])
    for(let i=0;i<count;++i) r.writeUInt32LE(b.readUInt32LE(table+8*i+4)+move,table+move+8*i+4);
  return r;
}
for(const k of [16,32,64,96]) {
  const name="aliases-"+k;
  const decl=sort+Array.from({length:k},(_,i)=>"term f"+i+":"+"wff > ".repeat(k-i%3)+"wff;\n").join("");
  const [pub,base]=input(name,decl,goal,"'h"),c=check(name,pub,suffixes(base,k));
  assert.equal(c.pooled,c.logical>c.physical);if(k>=32) assert.ok(c.pooled);rows.push({name,...c});
  if(k===64) {
    const moved=proofFirst(suffixes(base,k)),other=check("proof-first",pub,moved);
    assert.ok(other.pooled);rows.push({name:"proof-first",...other});
    const model=symbolicPublic(pub,"result",true,true),image=readFileSync(join(dir,"proof-first.xpr")),entries=layout(image);
    for(const [at,value,message] of [[1,1,/theorem or profile/],[3+40,7,/sort flags/]]) {
      const wrong=Buffer.from(image);wrong[entries[at].start+1]=value;
      verifyExplicit(wrong);assert.throws(()=>pinConversion(model,wrong),message);
    }
    const spec=save("proof-first.mm0",pub);
    const cli=join(dir,"proof-first-cli.xpr");
    checked(process.execPath,["mm0-compiler/compile.mjs",build,spec,join(dir,"proof-first.mmb"),"result",cli,"wasm","conversion","explicit"]);
    assert.deepEqual(readFileSync(cli),readFileSync(join(dir,"proof-first.xpr")));
    checked(process.execPath,["mm0-compiler/check-certificate.mjs",build,cli,"--public",spec,"result","conversion"]);
  }
}
for(const k of [8,16,32,64,128]) {
  const name="shift-"+k;
  const {decl,commands}=shiftedUnfoldings(k,k);
  const [pub,base]=input(name,decl,goal,"'h"),r=k,c=check(name,pub,replaceLast(base,commands));
  assert.equal(c.scans.unfolds,r); assert.equal(c.scans.unfoldNodes,r*(k+1)); assert.ok(c.scans.unfoldNodes<=r*c.replayM);
  rows.push({name,...c});
}
assert.equal(new Set(rows.filter(r=>r.name.startsWith("shift")).map(r=>r.M)).size,1);
// The two independently produced pin formats describe the same transitive
// macros. A wrong primitive in the private body changes the meaning.
{
  const k=64, name="opaque-aliases", prefix=sort+Array.from({length:k},(_,i)=>
    "term f"+i+":"+"wff > ".repeat(k-i%3)+"wff;\n").join("");
  const decl="def one (T:wff):wff; def two (T:wff):wff; ";
  const pub=Buffer.from(prefix+decl+goal+";"),model=symbolicPublic(pub,"result",true,true);
  let first;
  for(const index of [0,3]) {
    const defs=prefix+"local def secret (T:wff):wff = $ f"+index+" "+"T ".repeat(k)+"$; "+
      "abstract def one (T:wff):wff = $ secret T $; abstract def two (T:wff):wff = $ one T $; ";
    const [,base]=input(name+index,defs,goal,"'h"),aliased=suffixes(base,k);
    verifySource(pub,base,true);verifySource(pub,aliased,true);
    const ordinary=definitionInterpretation(model,base),shared=definitionInterpretation(model,aliased);
    assert.ok(ordinary.toString("ascii",0,35).startsWith("MM0 definition interpretation v1"));
    assert.ok(shared.toString("ascii",0,29).startsWith("MM0 definition directory v2"));
    const c=check(name+index,pub,aliased,ordinary),cert=readFileSync(join(dir,name+index+".xpr"));
    pinConversion(model,cert,shared); assert.ok(shared.length<=64+c.physical);
    pinConversion(model,compileConversion(model,base,shared),ordinary);
    if(index===0) {
      const bad=Buffer.concat([shared,Buffer.of(6)]);assert.throws(()=>pinConversion(model,cert,bad),/Trailing interpretation/);
      const missing=shared.subarray(0,shared.length-1);assert.throws(()=>pinConversion(model,cert,missing),/Missing interpretation/);
    }
    if(first) assert.throws(()=>pinConversion(model,cert,first),/interpretation differs/);
    first=shared;
  }
}
save("costs.json",JSON.stringify(rows,null,2)+"\n");
for(const r of rows) console.log(r.name,r.mmb,r.M,r.xpr,r.logical,r.physical,r.scans.unfoldNodes);
