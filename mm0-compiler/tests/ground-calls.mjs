import assert from "node:assert/strict";
import {spawnSync} from "node:child_process";
import {mkdirSync,mkdtempSync,readFileSync,writeFileSync} from "node:fs";
import {join,resolve} from "node:path";
import {fileURLToPath} from "node:url";
import {kernel,run} from "../../explicit/tools/run.mjs";
import {encodeNat,readNat} from "../nat.mjs";
import {verifySource,VerificationLimit} from "../verification.mjs";
import {readPublic} from "../explicit/public.mjs";
import {binaryRows,replay} from "../explicit/nonbinding.mjs";
import {checkGroundPlan,compileGroundCalls,pinGroundCalls,privateArrows} from "../explicit/ground-calls.mjs";
import {instantiateGround,interpretGround} from "../explicit/ground-model.mjs";
import {header,layout} from "../explicit/xpr.mjs";
import {erase} from "../explicit/erase.mjs";

const [buildPath,outputPath,...flags]=process.argv.slice(2), build=resolve(buildPath);
const work=outputPath ? resolve(outputPath) : mkdtempSync(join(build,"ground-calls-"));
mkdirSync(work,{recursive:true});
const here=fileURLToPath(new URL("../",import.meta.url)), checker=await kernel("checker");
const java=process.env.JAVA_HOME ? join(process.env.JAVA_HOME,"bin/java") : "java";
const specPath=join(work,"input.mm0"), scriptPath=join(work,"input.mm1"), proofPath=join(work,"input.mmb");
const plans=[];
const summary=["fixture\tarity\tcalls\tmmb-bytes\tentries\txpr-bytes\tmax-statement-bytes"];
function cmd(program,args,bytes,status=0) {
  const x=spawnSync(program,args,{input:bytes,timeout:30000});
  if (x.error) throw x.error;
  assert.equal(x.status,status,[program,...args,x.stderr,x.stdout].join(" "));
}
function stock(bytes,valid=true) {
  if (valid) run(checker,"check",bytes);
  else assert.throws(()=>run(checker,"check",bytes),WebAssembly.RuntimeError);
  if (process.env.EXPLICIT_CHECKER_JAR)
    cmd(java,["-jar",process.env.EXPLICIT_CHECKER_JAR,"check"],bytes,valid ? 0 : 1);
}
function input(atoms,laws,hyps,goal,proof,lemmas="") {
  const base="strict provable sort wff;\n"+atoms.map(a=>"term "+a+":wff;\n").join("");
  const prop=a=>"$ "+a+" $";
  const specRow=(name,args,b)=>name+": "+[...args,b].map(prop).join(" > ")+";\n";
  const scriptRow=(name,args,b,prefix)=>name+args.map((a,i)=>" ("+prefix+i+":"+prop(a)+")").join("")+": "+prop(b);
  return {spec:base+laws.map(([name,args,b])=>specRow("axiom "+name,args,b)).join("")+
      specRow("theorem result",hyps,goal),
    script:base+laws.map(([name,args,b])=>scriptRow("axiom "+name,args,b,"_h")+";\n").join("")+
      lemmas+scriptRow("pub theorem result",hyps,goal,"h")+" = "+proof+";\n"};
}
async function compile(source,label,k=0,r=1) {
  writeFileSync(specPath,source.spec); writeFileSync(scriptPath,source.script);
  cmd(process.env.MM0RS || "mm0-rs",["compile","--strip","-W",scriptPath,proofPath]);
  const mmb=readFileSync(proofPath);
  verifySource(Buffer.from(source.spec),mmb,true);
  const model=await readPublic(build,Buffer.from(source.spec),Buffer.from("result"));
  const bytes=compileGroundCalls(model,mmb), es=layout(bytes), theory=pinGroundCalls(model,bytes,es);
  stock(bytes);
  const row=model.rows[model.wanted], rules=model.rows.slice(0,model.wanted).map(r=>
    r.kind===2 ? [r.goal.head,...r.hyps.map(h=>h.head)] : []);
  plans.push({rules,hyps:row.hyps.map(h=>h.head),goal:row.goal.head,
    plan:[...theory.reasons].map(([a,r])=>[a,r.hyp===undefined ? 1 : 0,r.hyp ?? r.law])});
  const max=Math.max(...es.map(e=>e.end-e.classifier));
  assert.ok(max<=107);
  summary.push([label,k,r,mmb.length,es.length,bytes.length,max].join("\t"));
  writeFileSync(join(work,label+".xpr"),bytes);
  return {model,bytes,mmb,es,theory};
}
function proofGlobals(bytes,entry) {
  let at=entry.start;
  const ids=[], nat=()=>{ const [v,end]=readNat(bytes,at); at=end; return Number(v); };
  function skipRaw() {
    for (let slots=1;slots;) { const t=bytes[at++]; if (t>=2 && t<=4) ++slots; else { nat(); --slots; } }
  }
  for (let t=bytes[at++];t!==8;t=bytes[at++]) {
    if (t===5) ids.push(nat());
    else if (t===0 || t===1 || t===7) nat();
    else if (t===2 || t===3) { skipRaw(); if (t===2) skipRaw(); }
    else assert.equal(t,4);
  }
  assert.equal(at,entry.classifier); return ids;
}
// Independent de Bruijn construction of the exact telescope. In particular
// each equal-typed axiom contributes a separate binder.
function literalClassifier(model) {
  const cat=(...xs)=>Buffer.concat(xs), tag=n=>Buffer.of(n);
  const local=(depth,level)=>cat(tag(1),encodeNat(depth-1-level));
  const universe=Buffer.of(0,0), pi=(d,b)=>cat(tag(4),d,b);
  const holds=(a,depth)=>cat(tag(2),local(depth,1),local(depth,2+a));
  function clause(hs,b,depth) {
    const ds=hs.map((h,i)=>holds(h.head,depth+i));
    return ds.reduceRight((t,d)=>pi(d,t),holds(b.head,depth+hs.length));
  }
  const ds=[universe,pi(local(1,0),universe)];
  for (const _ of model.ops) ds.push(local(ds.length,0));
  for (const r of model.rows.slice(0,model.wanted))
    if (r.kind===2) ds.push(clause(r.hyps,r.goal,ds.length));
  const r=model.rows[model.wanted];
  return ds.reduceRight((t,d)=>pi(d,t),clause(r.hyps,r.goal,ds.length));
}
const atoms=["a","b","c","d","e","z"];
const laws=[["seed",[],"a"],["other",[],"a"],["lift",["a"],"b"],["also",["a"],"b"],
            ["left",["b"],"c"],["right",["b"],"d"],["join",["c","d"],"e"],["cycle",["z"],"z"]];
const core="theorem core (_x:$ a $) (y:$ a $): $ e $ = "+
  "(focus (have 'q '(also y)) '(join (left q) (right q)));\n";
const modelLaws=new Map(laws.map(([name],i)=>[i,xs=>[name,...xs]]));
const tree=x=>["join",["left",["also",x]],["right",["also",x]]];
for (const open of [false,true]) {
  const source=input(atoms,laws,open ? ["a","a"] : [],"e",open ? "'(core h0 h1)" : "'(core seed other)",core);
  const {model,bytes,mmb,es,theory}=await compile(source,"diamond-"+(open?"open":"closed"),2);
  const {rows,selected}=binaryRows(model,mmb), root=replay(model,rows,selected-1,mmb).root;
  const [lhs,rhs]=root.premises;
  assert.equal(lhs.premises[0],rhs.premises[0]); // actual MMB heap identity
  const proof=es.at(-2), actual=theory.laws.get(3).index;
  assert.equal(proofGlobals(bytes,proof).filter(id=>id===actual).length,1);
  assert.ok(privateArrows(theory,bytes,es).length>0);
  const slots=[...theory.atoms.slice(0,5).map(t=>t.id)];
  for (const i of [3,4,5,6]) {
    const {index,type}=theory.laws.get(i); slots.push(index,type.open);
  }
  const tail=theory.laws.get(6).type.tail;
  slots.push(tail.id,tail.open,theory.lib.bodies.length,theory.lib.bodies.length+3);
  writeFileSync(join(work,"diamond-"+(open?"open":"closed")+".slots"),slots.join(","));
  const inputs=open ? ["first","last"] : [], want=tree(open ? "last" : ["other"]);
  assert.deepEqual(interpretGround(model,bytes,modelLaws,inputs),want);
  const ordinary=instantiateGround(model,bytes), last=layout(ordinary).at(-1);
  assert.deepEqual(ordinary.subarray(last.classifier),literalClassifier(model)); stock(ordinary);
  const curry=(name,n,xs=[])=>xs.length===n ? [name,...xs] : x=>curry(name,n,[...xs,x]);
  const args=[null,x=>x,...atoms,...laws.map(([n,hs])=>curry(n,hs.length)),...inputs];
  assert.deepEqual(args.reduce((f,x)=>f(x),erase(ordinary).last),want);
  if (!open) {
    // Change the chosen seed alone. Both identical-typed certificates still
    // check, and their independently opened literal PTS inhabitants differ.
    const flip=Buffer.from(bytes), e=es.at(-1), other=theory.laws.get(1).index;
    const pos=flip.indexOf(Buffer.concat([Buffer.of(5),encodeNat(other)]),e.start);
    assert.ok(pos>=e.start && pos<e.classifier);
    flip[pos+1]=theory.laws.get(0).index; stock(flip); pinGroundCalls(model,flip);
    assert.deepEqual(interpretGround(model,flip,modelLaws,[]),tree(["seed"]));
    // A noncanonical private global can serve as the entire final proof.
    const extra=Buffer.concat([header,encodeNat(es.length+1),bytes.subarray(es[0].start),
      Buffer.of(5),encodeNat(es.length-1),Buffer.of(8),bytes.subarray(e.classifier)]);
    stock(extra); pinGroundCalls(model,extra);
    assert.deepEqual(interpretGround(model,extra,modelLaws,[]),want);
    // Replace the same operand by an axiom with an incompatible nominal type.
    flip[pos+1]=theory.laws.get(4).index; pinGroundCalls(model,flip); stock(flip,false);
    const out=join(work,"driver.xpr");
    for (const indexed of [false,true]) {
      if (indexed) cmd(process.env.MM0RS || "mm0-rs",["compile","-W",scriptPath,proofPath]);
      for (const backend of ["wasm","jvm"]) {
        cmd(process.execPath,[join(here,"compile.mjs"),build,specPath,proofPath,"result",out,backend,"ground-calls","explicit"]);
        assert.deepEqual(readFileSync(out),bytes);
      }
    }
    cmd(process.execPath,[join(here,"check-certificate.mjs"),build,out,"--public",specPath,"result","ground-calls"]);
    // Same atoms but a renamed goal at the same ordinal, or a reversed
    // public join signature, must reject the intact certificate.
    for (const spec of [source.spec.replace("theorem result: $ e $","theorem result: $ z $"),
      source.spec.replace("$ c $ > $ d $","$ d $ > $ c $")]) {
      const wrong=await readPublic(build,Buffer.from(spec),Buffer.from("result"));
      assert.throws(()=>pinGroundCalls(wrong,bytes));
    }
  }
}
// Arbitrary models can inspect both arguments even when their types agree.
for (const swap of [false,true]) {
  const rules=[["s0",[],"a"],["s1",[],"a"],["pair",["a","a"],"a"]];
  const names=swap ? ["s1","s0"] : ["s0","s1"];
  const {model,bytes}=await compile(input(["a"],rules,[],"a","'(pair "+names.join(" ")+")"),"ordered-"+swap,2);
  assert.deepEqual(interpretGround(model,bytes,new Map([[0,()=>"s0"],[1,()=>"s1"],[2,xs=>xs]]),[]),names);
}
{
  const source=input(["a"],[],["a","a"],"a","'h1");
  source.script=source.script.replace("(h0:","(_h0:");
  const {model,bytes}=await compile(source,"hypothesis");
  assert.equal(interpretGround(model,bytes,new Map(),["first","last"]),"last");
}
// For a pure cycle the public reader asks for Π(X:𝒰₀).X. Even an arbitrary
// private prefix and a well-typed identity from the positive fixture cannot
// establish that classifier. Compare the public prefix and stock typing separately.
{
  const {model,bytes,es,theory}=await compile(input(["a","z"],[["seed",[],"a"],["loop",["z"],"z"]],[],"a","'seed"),"cycle-control");
  const source=input(["a","z"],[["seed",[],"a"],["loop",["z"],"z"]],[],"z","'seed");
  const bad=await readPublic(build,Buffer.from(source.spec),Buffer.from("result"));
  const chunks=es.map(e=>Buffer.from(bytes.subarray(e.start,e.end)));
  chunks[theory.atoms[0].id-1][1]=1; // named result marker
  const last=es.at(-1);
  chunks[chunks.length-1]=Buffer.concat([bytes.subarray(last.start,last.classifier),Buffer.of(4,0,0,1,0)]);
  const forged=Buffer.concat([header,encodeNat(es.length),...chunks]);
  pinGroundCalls(bad,forged); stock(forged,false);
  assert.throws(()=>pinGroundCalls(bad,bytes)); assert.ok(!theory.reasons.has(1));
  assert.throws(()=>checkGroundPlan(bad,new Map([...theory.reasons,[1,{law:1}]])),/Unjustified/);
  assert.throws(()=>checkGroundPlan(model,new Map()),/Incomplete/);
  plans.push({rules:[[0],[1,1]],hyps:[],goal:1,plan:[[0,1,0]]});
}
// Keep the width of one call and the number of repeated calls independent.
for (const k of [1,2,4,8,16,32,64,128]) for (const r of [1,4,16]) {
  const laws=[["seed",[],"a"],["w",Array(k).fill("a"),"a"]];
  let proof="seed";
  for (let j=0;j<r;++j) proof="(w "+[proof,...Array(k-1).fill("seed")].join(" ")+")";
  const {model,bytes,es,theory}=await compile(input(["a"],laws,[],"a","'"+proof),"wide-"+k+"-"+r,k,r);
  assert.equal(theory.suffixes.length,k);
  assert.equal(es.slice(theory.lib.bodies.length).reduce((n,e)=>n+e.uses,0),k*r); // exactly one open for each consumed operand
  const real=new Map([[0,()=>0],[1,([x,...rest])=>1+rest.reduce((n,y)=>n+y,x)]]);
  assert.equal(interpretGround(model,bytes,real,[]),r);
}
// A private abstraction can have a wider telescope than any public axiom.
// Its last variable is the most recent binder; each call must select that
// slot even when all other variables have the same type.
for (const k of [3,65,129,256,257]) {
  const params=Array.from({length:k},(_,i)=>" ("+(i===k-1 ? "x" : "_h"+i)+":$ a $)").join("");
  const args=[...Array(k-1).fill("first"),"last"];
  const source=input(["a"],[["first",[],"a"],["last",[],"a"]],[],"a",
    "'(pick "+args.join(" ")+")","theorem pick"+params+": $ a $ = 'x;\n");
  let proof;
  try { proof=await compile(source,"private-"+k,k); }
  catch (e) {
    if (k!==257 || flags.includes("--extended-arity") || !(e instanceof VerificationLimit) ||
        e.message!=="MM0 verifier exhausted its hypothesis stack") throw e;
    console.log("The source verifier reached its hypothesis-stack capacity at 257."); continue;
  }
  const {model,bytes,theory,es}=proof;
  assert.equal(privateArrows(theory,bytes,es).length,k);
  assert.equal(interpretGround(model,bytes,new Map([[0,()=>0],[1,()=>1]]),[]),1);
}
// Increase fan-out at a fixed two-premise join. Each nonleaf actual is saved
// once in MMB and emitted once locally; many incoming edges never unroll it.
for (const depth of [1,4,8,16,32]) {
  const seed=[["s",[],"a"],["pair",["a","a"],"a"]], steps=[];
  let prev="s";
  for (let j=0;j<depth;++j) { steps.push("(have 'v"+j+" '(pair "+prev+" "+prev+"))"); prev="v"+j; }
  const {model,bytes,es,theory}=await compile(input(["a"],seed,[],"a","(focus "+steps.join(" ")+" '"+prev+")"),
    "saved-"+depth,2,depth);
  assert.equal(es.slice(theory.lib.bodies.length).reduce((n,e)=>n+e.uses,0),2*depth);
  assert.equal(es.length-theory.lib.bodies.length,depth);
  assert.equal(interpretGround(model,bytes,new Map([[0,()=>1n],[1,([l,r])=>l+r]]),[]),2n**BigInt(depth));
}
writeFileSync(join(work,"plans.json"),JSON.stringify(plans));
writeFileSync(join(work,"measurements.tsv"),summary.join("\n")+"\n");
console.log(summary.join("\n"));
console.log("Ground calls, source sharing, model specialization and public negative controls passed in",work);
