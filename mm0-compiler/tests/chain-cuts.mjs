import assert from "node:assert/strict";
import {spawnSync} from "node:child_process";
import {mkdirSync,mkdtempSync,readFileSync,writeFileSync} from "node:fs";
import {join,resolve} from "node:path";
import {fileURLToPath} from "node:url";
import {kernel,run} from "../../explicit/tools/run.mjs";
import {compileChainCuts,pinChainCuts} from "../explicit/chain-cuts.mjs";
import {instantiateCuts} from "../explicit/instantiate-cuts.mjs";
import {readPublic} from "../explicit/public.mjs";
import {header,layout} from "../explicit/xpr.mjs";
import {chainSources} from "../fixtures/ground-chain.mjs";
import {encodeNat} from "../nat.mjs";
import {verifySource} from "../verification.mjs";
import {erase} from "./explicit-erase.mjs";

const [buildPath,outputPath,...flags] = process.argv.slice(2);
const build = resolve(buildPath), work = outputPath ? resolve(outputPath) : mkdtempSync(join(build,"cuts-"));
mkdirSync(work,{recursive:true});
const here = fileURLToPath(new URL("../",import.meta.url));
const checker = await kernel("checker"), jar = process.env.EXPLICIT_CHECKER_JAR;
const java = process.env.JAVA_HOME ? join(process.env.JAVA_HOME,"bin/java") : "java";
function cmd(program,args,bytes,status=0) {
  const x = spawnSync(program,args,{input:bytes,timeout:30000});
  if (x.error) throw x.error;
  assert.equal(x.status,status,[program,...args,x.stderr].join(" "));
}
function stock(bytes,valid=true) {
  if (valid) run(checker,"check",bytes);
  else assert.throws(() => run(checker,"check",bytes),WebAssembly.RuntimeError);
  if (jar) cmd(java,["-jar",jar,"check"],bytes,valid ? 0 : 1);
}
const specPath=join(work,"input.mm0"), scriptPath=join(work,"input.mm1"), proofPath=join(work,"input.mmb");
async function source(spec,script,name="last",indexed=false) {
  writeFileSync(specPath,spec); writeFileSync(scriptPath,script);
  cmd(process.env.MM0RS || "mm0-rs",["compile",...(indexed ? [] : ["--strip"]),"-W",scriptPath,proofPath]);
  const mmb=readFileSync(proofPath);
  verifySource(Buffer.from(spec),mmb,true);
  const model=await readPublic(build,Buffer.from(spec),Buffer.from(name));
  if (indexed) {
    const stripped=join(work,"stripped.mmb");
    cmd(process.env.MM0RS || "mm0-rs",["compile","--strip","-W",scriptPath,stripped]);
    return {model,mmb:readFileSync(stripped)};
  }
  return {model,mmb};
}
function linked(entries) { return Buffer.concat([header,encodeNat(entries.length),...entries]); }
function record(bytes,e) { return bytes.subarray(e.start,e.end); }
const counts = flags.includes("--all-chains") ? Array.from({length:255},(_,i) => i+1) : [1,2,8,64,129,255];
const measurements=["atoms\tsource-bytes\tentries\tcertificate-bytes\tmax-statement-bytes"];
for (const n of counts) {
  const {spec,script} = chainSources(n);
  const {model,mmb} = await source(spec,script), bytes=compileChainCuts(model,mmb);
  pinChainCuts(model,bytes); stock(bytes);
  const entries=layout(bytes), max=Math.max(...entries.map(e => e.end-e.classifier));
  assert.equal(entries.length,4*n+1); assert.equal(max,8);
  assert.ok(bytes.length<=72+98*n);
  measurements.push([n,mmb.length,entries.length,bytes.length,max].join("\t"));
  writeFileSync(join(work,"cuts-"+n+".xpr"),bytes);
  if ([1,8,64].includes(n)) {
    const ordinary=instantiateCuts(model,bytes);
    stock(ordinary);
    const original=layout(ordinary).at(-1);
    const {expectedClassifier}=await import("../explicit/compiler.mjs");
    assert.deepEqual(ordinary.subarray(original.classifier),expectedClassifier(model,"nonbinding"));
    const inputs=[null,i=>i,...model.ops.keys(),["seed"],...Array.from({length:n-1},(_,i)=>xs=>[...xs,i])];
    assert.deepEqual(inputs.reduce((f,x)=>f(x),erase(ordinary).last),["seed",...Array.from({length:n-1},(_,i)=>i)]);
  }
}
writeFileSync(join(work,"measurements.tsv"),measurements.join("\n")+"\n");
console.log("Authenticated and checked",counts.length,"chain lengths.");

// The middle private lemma discards a proof on a different component. The
// three seeds and three edges each have distinct model realizers.
const base="strict provable sort wff;\nterm b:wff;\nterm z:wff;\nterm a:wff;\n";
const axioms=[["ab0","a","b"],["s0",null,"a"],["ab1","a","b"],["s1",null,"a"],
              ["ab2","a","b"],["s2",null,"a"],["zz",null,"z"]];
const declarations=m1=>axioms.map(([name,from,to])=>"axiom "+name+
  (m1 && from ? " (_h:$ "+from+" $)" : "")+": "+(!m1 && from ? "$ "+from+" $ > " : "")+
  "$ "+to+" $;\n").join("");
const name="result", spec=base+declarations(false)+"theorem result: $ b $;\n";
const cert=join(work,"result.xpr");
let last;
for (const [seed,edge] of [["s0","ab0"],["s1","ab2"],["s2","ab1"]]) {
  const script=base+declarations(true)+"theorem reset (_h:$ z $): $ a $ = '"+seed+";\n"+
    "theorem call (h:$ a $): $ b $ = '("+edge+" h);\npub theorem result: $ b $ = '(call (reset zz));\n";
  const {model,mmb}=await source(spec,script,name,seed==="s2");
  const bytes=compileChainCuts(model,mmb); stock(bytes); pinChainCuts(model,bytes);
  const entries=layout(bytes);
  assert.equal(Math.max(...entries.map(e=>e.end-e.classifier)),11);
  const observe=buf=>[null,i=>i,...model.ops.keys(),...axioms.map(([n,p])=>p ? xs=>[...xs,n] : [n])]
    .reduce((f,x)=>f(x),erase(buf).last);
  const ordinary=instantiateCuts(model,bytes); stock(ordinary);
  assert.deepEqual(observe(ordinary),[seed,edge]);
  for (const backend of ["wasm","jvm"]) {
    cmd(process.execPath,[join(here,"compile.mjs"),build,specPath,proofPath,name,cert,backend,"chain-cuts","explicit"]);
    assert.deepEqual(readFileSync(cert),bytes);
  }
  cmd(process.execPath,[join(here,"check-certificate.mjs"),build,cert,"--public",specPath,name,"chain-cuts"]);
  writeFileSync(join(work,"choices-"+seed+".xpr"),bytes);
  if (last) assert.notDeepEqual(bytes,last); last=bytes;
  // Add a private helper. Replace the first public witness by a reference
  // to it. Its statement is still public, its proof can be arbitrary XPR7.
  const chunks=entries.map(e=>record(bytes,e)), start=entries.length-6;
  const indirect=linked([...chunks.slice(0,start),chunks[start],Buffer.concat([Buffer.of(5),encodeNat(start),
    Buffer.of(8),bytes.subarray(entries[start].classifier,entries[start].end)]),...chunks.slice(start+1)]);
  stock(indirect); pinChainCuts(model,indirect);
  assert.deepEqual(observe(instantiateCuts(model,indirect)),[seed,edge]);
  const wrong=Buffer.from(bytes);
  wrong[entries[0].start+1]^=1; stock(wrong); assert.throws(()=>pinChainCuts(model,wrong),/declarations/);
}

// A single cut can cross both single-byte ordinal boundaries and have far
// more alternatives than arguments in any one target statement.
{
  const k=257, start="strict provable sort wff;\nterm a:wff;\nterm b:wff;\naxiom seed: $ a $;\n";
  const forms=m1=>Array.from({length:k},(_,i)=>"axiom e"+i+
    (m1 ? " (_h:$ a $): $ b $;\n" : ": $ a $ > $ b $;\n")).join("");
  const input=start+forms(false)+"theorem last: $ b $;\n";
  for (const i of [0,128,256]) {
    const {model,mmb}=await source(input,start+forms(true)+"pub theorem last: $ b $ = '(e"+i+" seed);\n");
    const bytes=compileChainCuts(model,mmb), entries=layout(bytes);
    stock(bytes); pinChainCuts(model,bytes);
    assert.equal(Math.max(...entries.map(e=>e.end-e.classifier)),11);
    const qs=erase(bytes).globals.slice(-k);
    const actual=qs.slice(1).reduce((chosen,q,j)=>q(null)(chosen)(j+1),qs[0](null)(0));
    assert.equal(actual,i);
  }
  console.log("257 alternatives at one cut retained the first, middle and last source slots.");
}

// Remove each essential declaration. Reconstruct the shortened public prefix
// and every classifier independently, including the empty seed at the gap.
// Give that exact classifier a fabricated proof which is valid at unary choice.
const n=6, intact=chainSources(n);
const {model:full,mmb}=await source(intact.spec,intact.script);
const good=compileChainCuts(full,mmb);
const goodEntries=layout(good), unaryRecord=i=>record(good,goodEntries[goodEntries.length-n+i]);
for (let gap=0; gap<n; ++gap) {
  const removed=gap===0 ? "seed" : "next"+(gap-1);
  const damaged=intact.spec.split("\n").filter(l=>!l.startsWith("axiom "+removed+":")).join("\n");
  writeFileSync(specPath,damaged);
  const model=await readPublic(build,Buffer.from(damaged),Buffer.from("last"));
  assert.throws(()=>pinChainCuts(model,good));
  const fields=[n-1,gap,0], rows=[];
  for (let j=gap+1; j<n; ++j) fields.push(j,1,j-1);
  for (const x of fields) rows.push(Buffer.of(0,x,8,0,0));
  const fake=unaryRecord(0);
  rows.push(Buffer.concat([fake.subarray(0,fake.length-8),Buffer.of(4,0,0,1,0)]));
  for (let j=gap+1; j<n; ++j) rows.push(unaryRecord(j));
  const forged=linked(rows);
  pinChainCuts(model,forged); stock(forged,false);
  writeFileSync(cert,forged);
  cmd(process.execPath,[join(here,"check-certificate.mjs"),build,cert,"--public",specPath,"last","chain-cuts"],undefined,1);
  // A well-typed true classifier substituted at the missing cut fails the pin.
  rows[fields.length]=fake;
  const wrong=linked(rows); stock(wrong); assert.throws(()=>pinChainCuts(model,wrong),/selector/);
}
console.log("Distinct seed and edge realizers, private calls, private XPR7 witnesses and all six removed declarations verified in",work);
