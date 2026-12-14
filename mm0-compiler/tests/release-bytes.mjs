// Exercises the installed programs and, when supplied, a fresh Rocq extraction.
import assert from "node:assert/strict";
import {spawnSync} from "node:child_process";
import {mkdirSync,readFileSync,readdirSync,writeFileSync} from "node:fs";
import {join,resolve} from "node:path";
import {fileURLToPath} from "node:url";
import {compileConversion,conversionRequests,emitRequests,pinConversion} from "../explicit/conversion.mjs";
import {matchDefinition} from "../explicit/conversion-replay.mjs";
import {Expressions} from "../explicit/nonbinding.mjs";
import {openConversion} from "../explicit/conversion-model.mjs";
import {sourceRows,tableImage} from "../explicit/conversion-source.mjs";
import {resolvePublic,symbolicPublic} from "../explicit/symbolic-public.mjs";
import {header,layout} from "../explicit/xpr.mjs";
import {encodeNat} from "../nat.mjs";
import {releaseLimits,VerificationLimit,verifyExplicit} from "../verification.mjs";
import {replaceLast} from "./mmb-program.mjs";

const [build,dir,oracle,fixtures]=process.argv.slice(2);
mkdirSync(dir,{recursive:true});
const home=fileURLToPath(new URL("../",import.meta.url));
const file=n=>join(dir,n), write=(n,b)=>{writeFileSync(file(n),b);return file(n);};
const read=n=>readFileSync(file(n));
function call(program,args,input,status=0,env={}) {
  const x=spawnSync(program,args,{input,env:{...process.env,...env},timeout:60000,maxBuffer:16*1024*1024});
  if(x.error) throw x.error;
  assert.equal(x.status,status,[program,...args,x.stderr].join(" "));return x.stdout;
}
const source=readFileSync(join(home,"fixtures/projections.mm0"));
const base=readFileSync(join(home,"fixtures/projections.mmb")), spec=write("proof.mm0",source);
const model=symbolicPublic(source,"second",true,true), limits=releaseLimits();
const dummySyntax=delim=>Buffer.from("sort obj; provable sort wff; term all {x:obj} (p:wff x):wff; "+
  "def wrap (p:wff) "+delim+":wff = $ all x p $; theorem id (p:wff): $ p $ > $ p $;");
for(const decl of ["(.x:obj)","{.x:obj}"])
  assert.deepEqual(symbolicPublic(dummySyntax(decl),"id",true,true).ops[1].dummies,[0]);
const indexed=Buffer.from(base);indexed.writeBigUInt64LE(120n,32);
assert.equal(tableImage(indexed,[{entry:48,begin:32,end:40}]).readBigUInt64LE(32),120n);
assert.equal(tableImage(indexed,[{entry:48,begin:48,end:56}]).readBigUInt64LE(32),0n);
function checkedProof(mmb,modelPath,test=spec,name="second") {
  const dest=file("compiled.xpr"); let previous;
  for(const backend of ["wasm","jvm"]) {
    call(process.execPath,[join(home,"compile.mjs"),build,test,mmb,name,dest,backend,"conversion","explicit",...(modelPath?[modelPath]:[])]);
    const cert=readFileSync(dest);
    if(previous) assert.deepEqual(cert,previous);
    call(process.execPath,[join(home,"check-certificate.mjs"),build,dest,"--public",test,name,"conversion",...(modelPath?[modelPath]:[])],
         undefined,0,{MM0_EXPLICIT_BACKEND:backend});
    previous=cert;
  }
  return previous;
}
const gate={op:"compare",share:false,a:0,b:0};
const ns=[0n,1n,127n,128n,16383n,16384n,(1n<<29n)-1n,1n<<29n,(1n<<60n)-1n,1n<<60n,(1n<<63n)-1n];
const requests=[{op:"reset"},...ns.map(n=>({op:"field",n})),gate,{...gate,share:true},{...gate,share:true},
  {op:"reset"},{...gate,share:true}];
const pair=emitRequests(requests,4096), frames=layout(pair);
const frame=(a,i,n)=>Buffer.concat([a.subarray(0,i),n,a.subarray(i+1)]);
const last=frames.at(-1), first=frames[0], citation=frames.at(-3), fwd=Buffer.from(pair);
fwd[citation.start+1]=frames.indexOf(citation);
const neg=[pair.subarray(0,-1),Buffer.concat([pair,Buffer.of(0)]),frame(pair,first.start+1,Buffer.of(128,0)),fwd,
  frame(pair,frames[ns.length-1].start+1,Buffer.of(255)),frame(pair,last.classifier,Buffer.of(3))];
const cr=Buffer.concat([header.subarray(0,-1),Buffer.of(13,10),pair.subarray(header.length)]);
for(const backend of ["wasm","jvm"]) {
  for(const b of [pair,cr]) verifyExplicit(b,undefined,backend);
  for(const b of neg) assert.throws(()=>verifyExplicit(b,undefined,backend),e=>!(e instanceof VerificationLimit)&&/rejected/.test(e.message));
}
assert.deepEqual(emitRequests(requests,pair.length),pair);
assert.throws(()=>emitRequests(requests,pair.length-1),VerificationLimit);

// A parser frame per pair of parentheses, independent of the host call stack.
const depth=10000, nested=Buffer.from("provable sort wff; theorem nested (p: wff): $ "+
  "( ".repeat(depth)+"p"+" )".repeat(depth)+" $;");
assert.equal(symbolicPublic(nested,"nested",true,true,{...limits,depth:depth+1}).wanted,0);
assert.throws(()=>symbolicPublic(nested,"nested",true,true,{...limits,depth}),VerificationLimit);
write("root.mm0",'import "proof.mm0";');
assert.deepEqual(resolvePublic(file("root.mm0"),{...limits,depth:2}).paths.length,2);
assert.throws(()=>resolvePublic(file("root.mm0"),{...limits,depth:1}),VerificationLimit);
write("cycle.mm0",'import "cycle.mm0";');
assert.throws(()=>resolvePublic(file("cycle.mm0")),/Circular/);

// Sym flips an outstanding reflexive conversion without growing the MM0 heap.
const steps=[[18,0],[22,0],[18,1],[22,0],[18,1],[18,3],[23,0]];
for(let i=0;i<210000;++i) steps.push([25,0]);
steps.push([24,0]);
const padded=Buffer.concat([replaceLast(base,steps),Buffer.alloc(1024*1024)]);
const big=write("large.mmb",padded), cert=checkedProof(big);
assert.ok(padded.length>1048576 && cert.length>1048576);
for(const backend of ["wasm","jvm"]) {
  assert.throws(()=>verifyExplicit(cert,{timeoutMs:10000,memoryMiB:1},backend),VerificationLimit);
  const wrongHeader=Buffer.from(cert);wrongHeader[0]=0;
  assert.throws(()=>verifyExplicit(wrongHeader,undefined,backend),
    e=>!(e instanceof VerificationLimit)&&/rejected/.test(e.message));
}
const before=read("compiled.xpr"), args=[join(home,"compile.mjs"),build,spec,big,"second",file("compiled.xpr"),"wasm","conversion","explicit"];
call(process.execPath,args,undefined,2,{MM0_MAX_INPUT_BYTES:String(padded.length-1)});
call(process.execPath,args,undefined,2,{MM0_MAX_OUTPUT_BYTES:String(cert.length-1)});
assert.deepEqual(read("compiled.xpr"),before);
const bad=write("bad.xpr",Buffer.concat([cert,Buffer.of(0)]));
call(process.execPath,[join(home,"check-certificate.mjs"),build,bad],undefined,1);
console.log("Both stocks and recipients accepted",padded.length,"MMB bytes and",cert.length,"XPR7 bytes. Checked limits, atomic output and depth",depth);

if(oracle) {
  function requestText(rs) {
    const id=x=>typeof x==="object"?x.id:x;
    return Array.from(rs,r=>r.op==="reset"?"R":r.op==="field"?"F "+r.n:
      [r.share?"C":"P",id(r.a),id(r.b)].join(" ")).join("\n")+"\n";
  }
  function rowsOf(mmb) {
    return Array.from(sourceRows(mmb),r=>{
      const list=a=>a==null?"null":"["+a.map(String).join(",")+"]";
      return "["+[r.kind,list(r.ds??[]),r.result??r.flags??"null",list(r.schema??r.body),list(r.program)].join(",")+"]";
    }).join("\n")+"\n";
  }
  const check=(op,bytes,rc=0)=>call(resolve(oracle),[op],bytes,rc);
  const empty=Buffer.alloc(45);
  base.copy(empty,0,0,5);for(const pos of [16,20,24]) empty.writeUInt32LE(40,pos);
  assert.deepEqual([...sourceRows(empty)],[]);assert.equal(check("mmb",empty).length,0);
  empty[40]=4;assert.throws(()=>[...sourceRows(empty)]);check("mmb",empty,1);
  const names=[], fresh=[];
  for(let l=0;l<4;++l) for(let r=0;r<4;++r) for(let a=0;a<4;++a) {
    names.push([l,r,a].join(" "));fresh.push(String(l!==a && r!==a));
  }
  assert.deepEqual(check("dummy",names.join("\n")).toString().trim().split("\n"),fresh);
  // Enumerate the same hash-consed DAGs for the host and the independently
  // extracted matcher. A formal actual uses atom 0, and atom 3 has wrong sort.
  const patterns=new Expressions(), offers=new Expressions(), info=new Map();
  const atoms=Array.from({length:4},(_,i)=>offers.parameter(i));
  for(const [i,e] of atoms.entries()) info.set(e,{atom:true,sort:+(i===3),mask:1n<<BigInt(i)});
  const operand=offers.intern(9,[atoms[0]]);
  info.set(operand,{atom:false,sort:0,mask:1n});
  const [a,d0,d1]=[0,1,2].map(i=>patterns.parameter(i));
  const child=patterns.intern(7,[d0,a]), shared=patterns.intern(8,[child,child]);
  const roots=[a,d0,d1,child,shared,patterns.intern(7,[d0,d0]),patterns.intern(7,[d0,d1])];
  const leaves=[operand,...atoms], pairs=leaves.flatMap(x=>leaves.map(y=>offers.intern(7,[x,y])));
  const terms=[...leaves,...pairs,...pairs.map((x,i)=>offers.intern(8,[x,pairs[(i+1)%pairs.length]])),
    ...pairs.map(x=>offers.intern(8,[x,x]))];
  const lines=["U 0"], expectedMatches=[];
  for(const p of roots) lines.push(p.head>=0?["P",p.id,p.head,...p.args.map(x=>x.id)].join(" "):
    p===a?"A "+p.id+" "+operand.id:"D "+p.id+" 0");
  for(const e of terms) lines.push(e.head>=0?["E",e.id,e.head,...e.args.map(x=>x.id)].join(" "):
    ["N",e.id,info.get(e).sort,-1-e.head].join(" "));
  const enough=1+roots.reduce((n,x)=>n+x.args.length,0);
  for(const p of roots) for(const e of terms) {
    const work={unfoldNodes:0,unfoldEdges:0};let ok=true;
    try { matchDefinition(p,e,[operand],[0,0],{info},work); } catch { ok=false; }
    lines.push(["?",enough,p.id,e.id].join(" "));expectedMatches.push(String(ok));
    if(ok) {
      assert.ok(work.unfoldNodes<=enough);assert.equal(work.unfoldNodes,1+work.unfoldEdges);
      lines.push(["?",work.unfoldNodes-1,p.id,e.id].join(" "));expectedMatches.push("false");
    }
  }
  assert.ok(expectedMatches.includes("true"));assert.ok(expectedMatches.includes("false"));
  assert.deepEqual(check("match",lines.join("\n")).toString().trim().split("\n"),expectedMatches);
  console.log(roots.length*terms.length,"memoized matches and",expectedMatches.length-roots.length*terms.length,"exact visit-limit controls agreed.");
  function pins(rs,b) {
    return Buffer.concat([Buffer.from(requestText(rs)+"\n"),b]);
  }
  assert.deepEqual(check("emit",requestText(requests)),pair);
  const unequal=[{...gate,b:1},{...gate,share:true,b:1},{...gate,share:true,b:2}];
  const mixed=emitRequests(unequal,4096);
  assert.deepEqual(check("emit",requestText(unequal)),mixed);check("pins",pins(unequal,mixed));
  check("stock",mixed,1);check("stores",mixed,1);
  for(const backend of ["wasm","jvm"]) assert.throws(()=>verifyExplicit(mixed,undefined,backend),/rejected/);
  // The last ordinary port repeats a classifier. A recipient can use the
  // preceding accepted proof by absolute reference in place of its identity.
  const original=compileConversion(model,base), slots=layout(original), target=slots.at(-1);
  const type=original.subarray(target.classifier,target.end);
  const prior=slots.findIndex(e=>e.end<=target.start && original.subarray(e.classifier,e.end).equals(type));
  assert.ok(prior>=0);
  const replaceProof=j=>Buffer.concat([original.subarray(0,target.start),Buffer.of(5),encodeNat(j),Buffer.of(8),type]);
  const equivalent=replaceProof(prior), illTyped=replaceProof(0);
  const reqs=Array.from(conversionRequests(model,base));
  for(const b of [equivalent,illTyped]) {
    pinConversion(model,b);check("pins",pins(reqs,b));
    for(const backend of ["wasm","jvm"]) {
      if(b===equivalent) verifyExplicit(b,undefined,backend);
      else assert.throws(()=>verifyExplicit(b,undefined,backend),/rejected/);
    }
  }
  check("pins",pins(reqs,original.subarray(0,target.start)),1);
  check("pins",pins(reqs,Buffer.concat([original,Buffer.of(0)])),1);
  for(const b of [pair,cr]) { assert.equal(+check("read",b),frames.length); check("stock",b);check("stores",b); }
  const grown=emitRequests([...requests,...Array.from({length:35},()=>({...gate,share:true}))],8192);
  check("stores",grown);
  for(const backend of ["wasm","jvm"]) verifyExplicit(grown,undefined,backend);
  for(const b of neg) { check("read",b,1); check("stock",b,1); }
  // An earlier marker is a legal index but its type is not the cited product.
  const wrongCitation=Buffer.from(pair);wrongCitation[citation.start+1]=0;
  assert.equal(+check("read",wrongCitation),frames.length);check("stock",wrongCitation,1);check("stores",wrongCitation,1);
  for(const backend of ["wasm","jvm"]) assert.throws(()=>verifyExplicit(wrongCitation,undefined,backend),/rejected/);
  // Read the optional ordinary interpretation independently. Bound names
  // become their distance to a binder, including dependencies of each formal.
  function clauseWords(state) {
    const {model,rows}=openConversion(state),row=rows.at(-1),slots=row.formals;
    const atomSlots=ds=>ds.flatMap((d,i)=>d.atom?[i]:[]);
    const which=atomSlots(slots),symbols=new Map(state.publicOps.map((h,i)=>[h,i]));
    const out=[row.hyps.length];
    const emitName=(i,ctx)=>{
      const level=ctx.indexOf(i);
      if(level>=0) out.push(0,level);
      else {const idx=which.indexOf(i);assert.ok(idx>=0);out.push(1,idx);}
    };
    function term(e,ctx) {
      if(e.head<0) {
        const i=-1-e.head, d=slots[i];
        if(!d || d.atom) emitName(i,ctx);
        else {
          const deps=which.filter(j=>d.mask&slots[j].mask);
          out.push(2,i,deps.length);for(const j of deps) emitName(j,ctx);
        }
        return;
      }
      const h=model.ops[e.head],ds=h.formals,bs=atomSlots(ds);
      assert.ok(!h.def && symbols.has(e.head));
      const kept=ds.flatMap((d,i)=>(!d.atom || d.mask&h.result.mask)?[i]:[]);
      for(const i of kept) out.push(4);
      out.push(3,symbols.get(e.head));
      for(const i of kept) {
        if(ds[i].atom) emitName(-1-e.args[i].head,ctx);
        else {
          const under=bs.filter(j=>ds[i].mask&ds[j].mask);
          for(const j of under) out.push(5,ds[j].sort);
          term(e.args[i],[...under.map(j=>-1-e.args[j].head).reverse(),...ctx]);
        }
      }
    }
    for(const e of [...row.hyps,row.goal]) term(e,[]);
    return out.map(String).join("\n")+"\n";
  }
  let sources=0,files=0;
  function compare(mmb,pub,expected,pin) {
    assert.equal(check("mmb",mmb).toString(),rowsOf(mmb));++sources;
    const c=compileConversion(pub,mmb,pin);
    if(expected) assert.deepEqual(c,expected);
    const normalized=call(resolve(oracle),["schema",String(pub.wanted)],mmb);
    assert.equal(normalized.toString(),clauseWords(pinConversion(pub,c,pin)));
    const rs=Array.from(conversionRequests(pub,mmb,pin));
    assert.deepEqual(check("emit",requestText(rs)),c);check("pins",pins(rs,c));
    assert.equal(+check("read",c),layout(c).length);check("stock",c);
    assert.equal(+check("public",c).toString().split(" ")[0],pub.wanted);++files;
  }
  const opening="sort obj; strict provable sort wff; term all {x:obj} (P:wff x):wff; "+
    "term pair:wff > wff > wff; def wrap (P:wff) (.x:obj):wff = $ all x P $; "+
    "axiom both (P Q:wff): $ pair ( wrap P ) ( wrap Q ) $; ";
  const theorem="theorem twice (P:wff): $ pair ( wrap P ) ( wrap P ) $";
  const sharedSpec=write("shared.mm0",opening+theorem+";");
  const script=write("shared.mm1",opening+"pub "+theorem+" = 'both;");
  const sharedPath=file("shared.mmb");
  call(process.env.MM0RS || "mm0-rs",["compile","--strip","-W",script,sharedPath]);
  const twice=checkedProof(sharedPath,undefined,sharedSpec,"twice");
  const anonymous=write("anonymous.mm0",opening.replace("(.x:obj)","(._ .x ._:obj)")+theorem+";");
  assert.deepEqual(checkedProof(sharedPath,undefined,anonymous,"twice"),twice);
  const sharedModel=symbolicPublic(read("shared.mm0"),"twice",true,true);
  compare(read("shared.mmb"),sharedModel,twice);check("shared",read("shared.mmb"));
  assert.deepEqual(check("shared-file",read("shared.mmb")),twice);
  // The unifier must establish a provable sort for every sequent root.
  const unprovable=Buffer.from(read("shared.mmb"));unprovable[41]&=~4;
  assert.throws(()=>compileConversion(sharedModel,unprovable),/sort flags/);
  call(resolve(oracle),["schema",String(sharedModel.wanted)],unprovable,1);
  const expanded=openConversion(pinConversion(sharedModel,twice)).rows;
  assert.deepEqual(expanded.map(r=>r.goal.args.map(x=>-1-x.args[0].head)),[[2,3],[1,1]]);
  check("shared",replaceLast(read("shared.mmb"),[[18,0],[18,0],[20,0]]),1);
  // Same Ref 0 under every legal width, independent of minimality.
  const pt=base.readUInt32LE(24);let p=pt;
  for(let i=0;i<2;++i) p+=base.readUIntLE(p+1,[0,1,2,4][base[p]>>>6]);
  const start=p+[1,2,3,5][base[p]>>>6];
  for(const [code,width] of [[0,0],[1,1],[2,2],[3,4]]) {
    const c=Buffer.concat([base.subarray(0,start),Buffer.of(18+64*code),Buffer.alloc(width),base.subarray(start+1)]);
    c[p+1]+=width;compare(c,model);check("projection",c);
    for(const backend of ["wasm","jvm"]) verifyExplicit(compileConversion(model,c),undefined,backend);
  }
  check("projection",padded);check("stock",cert);assert.equal(+check("layout",cert),layout(cert).length);
  const wrong=replaceLast(base,[[18,0],[22,0],[18,1],[22,0],[18,2]]);
  check("projection",wrong,1);
  // A guard ticket cannot be consumed before its outstanding equality.
  const unfinished=replaceLast(base,[[18,0],[22,0],[18,1],[22,0],[18,1],[18,3],[23,0],[28,0],[30,0]]);
  check("projection",unfinished,1);
  for(const n of [255,256,65535,65536,0xffffffff]) {
    const malformed=replaceLast(base,[[18,n]]);
    assert.equal(check("mmb",malformed).toString(),rowsOf(malformed));
    check("projection",malformed,1);
  }
  const wrongOffset=Buffer.from(base);wrongOffset.writeUInt32LE(0xffffffff,20);
  for(const b of [wrongOffset,base.subarray(0,39),base.subarray(0,-4)]) {
    assert.throws(()=>[...sourceRows(b)]);check("mmb",b,1);
  }
  if(fixtures) for(const n of readdirSync(fixtures).filter(f=>/^(aliases-\d+|shift-\d+|proof-first)\.mm0$/.test(f))) {
    const path=join(fixtures,n.slice(0,-4)),pub=symbolicPublic(readFileSync(path+".mm0"),"result",true,true);
    compare(readFileSync(path+".mmb"),pub,readFileSync(path+".xpr"));
  }
  console.log(sources,"source directories and",files,"complete writer and public-reader outputs and interpreted theorem clauses matched Rocq extraction.");
}
