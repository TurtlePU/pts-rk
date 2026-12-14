import assert from "node:assert/strict";
import {spawnSync} from "node:child_process";
import {mkdtempSync, readFileSync, writeFileSync} from "node:fs";
import {join, resolve} from "node:path";
import {fileURLToPath} from "node:url";
import {binaryRows} from "../explicit/nonbinding.mjs";
import {readPublic} from "../explicit/public.mjs";
import {expectedClassifier} from "../explicit/compiler.mjs";
import {header, layout} from "../explicit/xpr.mjs";
import {chainSources, groundChainModel} from "../fixtures/ground-chain.mjs";
import {specialize} from "./chain-specialization.mjs";
import {taggedTheory} from "../explicit/tagged.mjs";
import {instantiateTagged} from "../explicit/instantiate-tagged.mjs";
import {erase} from "./explicit-erase.mjs";
import {app, arrow, encode, pi, u0, u1} from "./target.mjs";

const here = fileURLToPath(new URL("../",import.meta.url));
const build = resolve(process.argv[2]);
const work = mkdtempSync(join(build,"explicit-"));
const spec = join(work,"input.mm0"), script = join(work,"input.mm1");
const proof = join(work,"input.mmb"), output = join(work,"theorem.xpr");
const modelPath = join(work,"model.xpr");
const jar = process.env.EXPLICIT_CHECKER_JAR;
const java = process.env.JAVA_HOME ? join(process.env.JAVA_HOME,"bin/java") : "java";

function run(program,args,input,expected=0) {
  const result = spawnSync(program,args,{input,timeout:30000,encoding:"utf8"});
  if (result.error) throw result.error;
  assert.equal(result.signal,null);
  assert.equal(result.status,expected,[program,...args,result.stderr,result.stdout].join(" "));
}
function buildSource(m0,m1) {
  writeFileSync(spec,m0); writeFileSync(script,m1);
  run(process.env.MM0RS || "mm0-rs",["compile","--strip","-W",script,proof]);
}
function compile(name,profile,backend="wasm",status=0) {
  const model = profile === "ground-unary" ? [modelPath] : [];
  run(process.execPath,[join(here,"compile.mjs"),build,spec,proof,name,output,backend,profile,"explicit",...model],undefined,status);
}
function pin(name,profile,status=0) {
  const model = profile === "ground-unary" ? [modelPath] : [];
  run(process.execPath,[join(here,"check-certificate.mjs"),build,output,"--public",spec,name,profile,...model],undefined,status);
}
async function inspect(name,profile,label) {
  const start=performance.now();
  compile(name,profile);
  const published=performance.now();
  pin(name,profile);
  const verified=performance.now();
  const bytes = readFileSync(output), entries = layout(bytes), sizes = entries.map(e => e.end-e.classifier);
  if (jar) run(java,["-jar",jar,"check"],bytes);
  const source = readFileSync(proof);
  const parseStart=performance.now();
  const model = await readPublic(build,readFileSync(spec),Buffer.from(name));
  const publicEnd=performance.now();
  const {rows} = binaryRows(model,source);
  const binaryEnd=performance.now();
  const p = rows.reduce((a,r) => a+r.proofBytes,0);
  const sum = field => entries.reduce((a,e) => a+e[field],0);
  let instructions=0,unifierScans=0;
  for (const r of rows) for (let at=r.begin; at<r.end;) {
    const b=source[at++], width=[0,1,2,4][b>>>6], op=b&63;
    if (op===0x14 || op===0x15) {
      const callee=rows[width ? source.readUIntLE(at,width) : 0];
      unifierScans+=callee.unifierBytes;
    }
    ++instructions; at+=width;
  }
  const record = [label,p,source.length-p,source.length,Math.max(...rows.map(r => 8+r.unifierBytes)),
    bytes.length,Math.max(...sizes),sizes.join(","),sum("annotations"),sum("paths"),sum("uses"),
    profile === "ground-unary" ? readFileSync(modelPath).length : 0,instructions,unifierScans];
  console.log(record.join("\t"));
  times.push([label,published-start,verified-published,publicEnd-parseStart,binaryEnd-publicEnd]
    .map(x => typeof x === "string" ? x : x.toFixed(3)).join("\t"));
  return {bytes,sizes,paths:sum("paths"),classifier:bytes.subarray(entries.at(-1).classifier)};
}

const times=["case\tcompile-and-verify-ms\tpublic-pin-and-check-ms\tpublic-parse-ms\tbinary-table-ms"];
console.log("Case\tP\tD\tMMB\tM\tXPR7\tm\tstatements\tannotations\tpaths\tUse\tpublic-model\tMMB-instructions\tcallee-unifier-bytes");
const prop = "strict provable sort wff;\n";
const theorem = "theorem pick (A:wff)";
const repeat = (k,f) => Array.from({length:k},(_,i) => f(i));
const premises = k => repeat(k,() => "$ A $").join(" > ");
const large = process.argv.includes("--series");
const testedLengths = new Set();
const adaptations = ["atoms\titerator\tmap\tcombined\tlargest-statement"];
async function checkChain(k, name="last", suffix=String(k), makeAdapter=false) {
  const result = await inspect(name,"abstract-chain","abstract-chain-"+suffix);
  const bits = (k-1).toString(2).slice(1);
  let cost = k===1 ? 252 : 308, slope = 0, statement = k===1 ? 47 : 50;
  for (const bit of bits) {
    cost += (bit==="1" ? 577 : 535) + slope;
    slope += bit==="1" ? 92 : 79;
    statement += bit==="1" ? 21 : 18;
  }
  assert.equal(result.bytes.length,37+cost+1095*bits.includes("0")+1202*bits.includes("1"));
  assert.equal(result.classifier.length,statement);
  const trace = erase(result.bytes).last(null)(null)(x => x+1)
    (x => path => [...path,x])(0)([]);
  assert.deepEqual(trace,repeat(k-1,i => i));
  compile(name,"abstract-chain","jvm"); assert.deepEqual(readFileSync(output),result.bytes);
  writeFileSync(join(work,"chain-"+suffix+".xpr"),result.bytes);
  if (suffix === String(k)) {
    testedLengths.add(k);
    const model = await readPublic(build,readFileSync(spec),Buffer.from(name));
    writeFileSync(join(work,"model-"+k+".raw"),expectedClassifier(model,"nonbinding"));
  }
  if (makeAdapter) {
    const model = await readPublic(build,readFileSync(spec),Buffer.from(name));
    const {file,map} = specialize(model,result.bytes);
    if (jar) run(java,["-jar",jar,"check"],file);
    writeFileSync(output,file); pin(name,"nonbinding");
    const applyAll = (f,args) => args.reduce((value,arg) => value(arg),f);
    const rules = model.rows.slice(0,model.wanted).filter(r => r.kind===2);
    const mentioned = new Set(rules.flatMap(r => [...r.hyps,r.goal].map(e => e.head)));
    const actual = applyAll(erase(file).last,[null,i => i,...[...model.ops.keys()].filter(i => mentioned.has(i))]);
    const axiom = row => row.hyps.length ? xs => [...xs,row.goal.head] : [row.goal.head];
    const unique = new Map(rules.map(r => [JSON.stringify([r.hyps[0]?.head,r.goal.head]),r]));
    const order = [];
    for (let i=model.rows[model.wanted].goal.head; i!==undefined;) {
      order.unshift(i);
      i=rules.find(r => r.goal.head===i).hyps[0]?.head;
    }
    assert.deepEqual(applyAll(actual,[...unique.values()].map(axiom)),order);
    adaptations.push([suffix,result.bytes.length,map.length,file.length,
      Math.max(...layout(file).map(e => e.end-e.classifier))].join("\t"));
  }
  const tagged = await inspect(name,"tagged-unary","tagged-"+suffix);
  assert.ok(Math.max(...tagged.sizes)<=13);
  if (suffix === String(k)) writeFileSync(join(work,"tagged-"+suffix+".xpr"),tagged.bytes);
  if (k===64 || suffix==="permuted-private") {
    const model = await readPublic(build,readFileSync(spec),Buffer.from(name));
    const literal = instantiateTagged(model,tagged.bytes);
    if (jar) run(java,["-jar",jar,"check"],literal);
    writeFileSync(output,literal); pin(name,"nonbinding");
    if (k===64) {
      compile(name,"nonbinding"); assert.deepEqual(readFileSync(output),literal);
      compile(name,"tagged-unary","jvm"); assert.deepEqual(readFileSync(output),tagged.bytes);
    }
  }
}
for (const k of large ? [8,16,32,64,128,240] : [16,64]) {
  const body = prop + theorem + ": " + premises(k+1) + ";\n";
  const expected = encode(pi([["A",u0]],pi(repeat(k,i => ["h"+i,"A"]),"A")));
  for (const pick of new Set([0,Math.floor(k/2),k-1])) {
    const variables = repeat(k,i => "("+(i === pick ? "v" : "_v")+i+": $ A $)").join(" ");
    buildSource(body,prop+"pub "+theorem+" "+variables+": $ A $ = 'v"+pick+";\n");
    const result = await inspect("pick","projection","pick-"+k+"-"+pick);
    assert.deepEqual(result.classifier,expected);
    assert.equal(repeat(k,i => i).reduce((f,x) => f(x),erase(result.bytes).last("A")),pick);
    assert.ok(result.bytes.length < 190*(k+1));
  }
}

const base = join(here,"tests/fixtures/composition");
buildSource(readFileSync(base+".mm0"),readFileSync(base+".mm1"));
const holds = p => app("PrW",p), impl = (a,b) => app("PrF",app("imp",a,b));
const composition = encode(pi([
  ["W",u0],["PrW",arrow("W",u0)],["F",u0],["PrF",arrow("F",u1)],["imp",arrow("W",arrow("W","F"))],
  ["mp",pi([["a","W"],["b","W"],["f",impl("a","b")],["x",holds("a")]],holds("b"))],
  ["P","W"],["Q","W"],["R","W"],["x",holds("P")],["pq",impl("P","Q")],["qr",impl("Q","R")]
],holds("R")));
for (const name of ["direct","two","shared"]) {
  const result = await inspect(name,"nonbinding",name);
  assert.deepEqual(result.classifier,composition);
  assert.equal(result.sizes.length,{direct:1,two:2,shared:3}[name]);
  compile(name,"nonbinding","jvm");
  assert.deepEqual(readFileSync(output),result.bytes);
}

const duo = k => { let x="A"; while (k--) x="( f "+x+" "+x+" )"; return x; };
const unary = "strict sort obj;\n"+prop+"term f (A B:obj): obj;\nterm p (A:obj): wff;\n";
for (const k of large ? [0,1,2,4,8,12] : [2,8]) {
  const term = "$ "+duo(k)+" $";
  const op = prop+"term f (A B:wff): wff;\n";
  buildSource(op+"theorem id (A:wff): "+term+" > "+term+";\n",
    op+"pub theorem id (A:wff) (h: "+term+"): "+term+" = 'h;\n");
  const shared = await inspect("id","nonbinding","public-doubling-"+k);
  // Used by the extracted Rocq witness as an independent full-file comparison.
  writeFileSync(join(work,"doubling-"+k+".xpr"),shared.bytes);
  assert.ok(shared.bytes.length <= 256*(k+1));
  const predicates = unary+"term ok (B:obj): wff;\naxiom mk (A:obj): $ p A $;\n";
  buildSource(predicates+"axiom drop (A B:obj): $ p A $ > $ ok B $;\ntheorem done (A:obj): $ ok A $;\n",
    predicates+"axiom drop (A B:obj) (_h:$ p A $): $ ok B $;\n"+
    "pub theorem done (A:obj): $ ok A $ = (focus (have 'h $ p "+duo(k)+" $ 'mk) '(drop h));\n");
  const actual = await inspect("done","nonbinding","private-doubling-"+k);
  assert.ok(actual.bytes.length <= 900+85*k);
}
for (const k of large ? [2,4,8,12] : [2,4]) {
  const m0 = unary+"axiom intro (B:obj): $ p ( f B B ) $;\n";
  const claim = "theorem twice (A:obj): $ p "+duo(k)+" $";
  buildSource(m0+claim+";\n",m0+"pub "+claim+" = 'intro;\n");
  const cast = await inspect("twice","nonbinding","converted-doubling-"+k);
  assert.ok(cast.paths > 0);
  assert.ok(cast.paths < 120*(k+1));
  const corrupt = Buffer.from(cast.bytes), {mark} = erase(corrupt);
  assert.ok(corrupt[mark] < 126); corrupt[mark]=126;
  writeFileSync(output,corrupt); pin("twice","nonbinding",1);
  if (jar) run(java,["-jar",jar,"check"],corrupt,1);
}

const small = "theorem id (A:wff): $ A $ > $ A $;\n";
const smallProof = "pub theorem id (A:wff) (h:$ A $): $ A $ = 'h;\n";
let unused;
for (const k of large ? [1,8,16,32,64] : [1,8]) {
  const sig = prop+repeat(k,i => "term c"+i+": wff;\n").join("");
  buildSource(sig+small,sig+smallProof);
  const smallResult = await inspect("id","nonbinding","unused-operators-"+k);
  if (unused) assert.deepEqual(smallResult.bytes,unused);
  unused = smallResult.bytes;
  const axioms = repeat(k,i => "axiom law"+i+": $ c"+i+" $;\n").join("");
  buildSource(sig+axioms+small,sig+axioms+smallProof);
  const withAxioms = await inspect("id","nonbinding","irrelevant-axioms-"+k);
  assert.deepEqual(withAxioms.bytes,unused);
  const chain=chainSources(k);
  buildSource(chain.spec,chain.script);
  const original=await inspect("last","nonbinding","essential-axioms-"+k);
  writeFileSync(join(work,"original-"+k+".xpr"),original.bytes);
  await checkChain(k,"last",String(k),k<=16);
  assert.deepEqual(original.classifier,readFileSync(join(work,"model-"+k+".raw")));
  const model = groundChainModel(k,7); writeFileSync(modelPath,model);
  const concrete = await inspect("last","ground-unary","realized-chain-"+k);
  const last = erase(concrete.bytes).last;
  assert.equal(k%2 ? last : last("x"),7);
  assert.ok(Math.max(...concrete.sizes) <= 11);
  assert.ok(concrete.bytes.length <= model.length + 18*(k+1));
  compile("last","ground-unary","jvm"); assert.deepEqual(readFileSync(output),concrete.bytes);
  // Both public interpretations check and have identical classifiers at every
  // entry. Only the chosen seed differs, so pinning final types alone is insufficient.
  writeFileSync(modelPath,groundChainModel(k,8)); pin("last","ground-unary",1);
  run(process.execPath,[join(here,"../explicit/tools/run.mjs"),"check"],readFileSync(modelPath));
}
if (large) {
  const chain=chainSources(129);
  buildSource(chain.spec,chain.script); writeFileSync(modelPath,groundChainModel(129));
  const long=await inspect("last","ground-unary","realized-chain-129");
  assert.equal(erase(long.bytes).last,7);
  await checkChain(129);
}

// Changing the length changes the mathematical claim. Permuting atoms and
// axioms changes the specialization while preserving the proof's ordered path.
for (const k of large ? [2,3,4,5,6,7,10,13,31,33,65,128,255] : [2,6]) {
  const chain=chainSources(k); buildSource(chain.spec,chain.script);
  pin("last","abstract-chain",1);
  await checkChain(k,"last",String(k),k<=7);
}
const shuffled=prop+"term b:wff;\nterm c:wff;\nterm a:wff;\n";
const chainSpec=shuffled+"axiom bc: $ b $ > $ c $;\naxiom start: $ a $;\naxiom ab: $ a $ > $ b $;\n";
const chainScript=shuffled+"axiom bc (_h:$ b $): $ c $;\naxiom start: $ a $;\naxiom ab (_h:$ a $): $ b $;\n";
buildSource(chainSpec+"theorem end: $ c $;\n",chainScript+
  "theorem skip (h:$ a $): $ c $ = '(bc (ab h));\npub theorem end: $ c $ = '(skip start);\n");
await checkChain(3,"end","permuted-private",true);
const branches=prop+"term a:wff;\nterm b:wff;\nterm c:wff;\nterm z:wff;\nterm unused:wff;\naxiom seed: $ a $;\n";
buildSource(branches+"axiom ab: $ a $ > $ b $;\naxiom bc: $ b $ > $ c $;\n"+
  "axiom az: $ a $ > $ z $;\naxiom zz: $ z $ > $ z $;\ntheorem end: $ c $;\n",
  branches+"axiom ab (_h:$ a $): $ b $;\naxiom bc (_h:$ b $): $ c $;\n"+
  "axiom az (_h:$ a $): $ z $;\naxiom zz (_h:$ z $): $ z $;\n"+
  "theorem reset (_h:$ z $): $ a $ = 'seed;\npub theorem end: $ c $ = '(bc (ab (reset (zz (az seed)))));\n");
await checkChain(3,"end","branch-discard",true);
const originalOutput=readFileSync(output);
const fork=chainSources(3);
buildSource(fork.spec.replace("theorem last","axiom jump: $ c0 $ > $ c2 $;\ntheorem last"),
            fork.script.replace("pub theorem last","axiom jump (_h:$ c0 $): $ c2 $;\npub theorem last"));
compile("last","abstract-chain","wasm",1);
assert.deepEqual(readFileSync(output),originalOutput);
// Five and six steps use the same number of literal bytes. The two
// significant digits occur in the opposite order.
const five=chainSources(6), six=chainSources(7);
buildSource(five.spec,five.script); compile("last","abstract-chain");
const fiveBytes=readFileSync(output), fiveEnd=layout(fiveBytes).at(-1);
buildSource(six.spec,six.script); pin("last","abstract-chain",1);
compile("last","abstract-chain"); pin("last","abstract-chain");
const sixBytes=readFileSync(output), sixEnd=layout(sixBytes).at(-1);
assert.equal(fiveEnd.end-fiveEnd.classifier,sixEnd.end-sixEnd.classifier);
assert.notDeepEqual(fiveBytes.subarray(fiveEnd.classifier),sixBytes.subarray(sixEnd.classifier));
writeFileSync(join(work,"adaptations.tsv"),adaptations.join("\n")+"\n");

// Two proofs of the same public goal can carry different edge realizers.
const names=["seed","left","right","bd","cd","loop"];
const edges=[[null,"a"],["a","b"],["a","c"],["b","d"],["c","d"],["d","d"]];
const diamond=prop+["a","b","c","d"].map(v=>"term "+v+": wff;\n").join("");
const laws=script=>edges.map(([a,b],i)=>"axiom "+names[i]+(a && script ? " (_h:$ "+a+" $)" : "")+
  ": "+(a && !script ? "$ "+a+" $ > " : "")+"$ "+b+" $;\n").join("");
const branchesToTest=[["lo","(bd (left seed))",["seed","left","bd"]],
  ["hi","(cd (right seed))",["seed","right","cd"]],
  ["turns","(twice lo)",["seed","left","bd","loop","loop"]]];
const privateLoop="theorem twice (h:$ d $): $ d $ = '(loop (loop h));\n";
buildSource(diamond+laws(false)+branchesToTest.map(([n])=>"theorem "+n+": $ d $;\n").join(""),
  diamond+laws(true)+privateLoop+branchesToTest.map(([n,body])=>"pub theorem "+n+": $ d $ = '"+body+";\n").join(""));
for (const [name,,expected] of branchesToTest) {
  const t=await inspect(name,"tagged-unary","tagged-diamond-"+name);
  const model=await readPublic(build,readFileSync(spec),Buffer.from(name));
  const result=instantiateTagged(model,t.bytes);
  if (jar) run(java,["-jar",jar,"check"],result);
  const inputs=[null,x=>x,0,1,2,3,["seed"],...names.slice(1).map(n=>xs=>[...xs,n])];
  assert.deepEqual(inputs.reduce((f,x)=>f(x),erase(result).last),expected);
  if (name!=="lo") continue;
  const theory=taggedTheory(model), last=layout(t.bytes).at(-1);
  function replaceBody(body) {return Buffer.concat([t.bytes.subarray(0,last.start),body,Buffer.of(8),t.classifier]);}
  // The actual stock classifier is inhabited without any MM0 axiom.
  const fabricated=replaceBody(theory.atoms[3].witness);
  run(process.execPath,[join(here,"../explicit/tools/run.mjs"),"check"],fabricated);
  if (jar) run(java,["-jar",jar,"check"],fabricated);
  writeFileSync(output,fabricated); pin(name,"tagged-unary",1);
  // This is a legal instruction sequence whose middle labels disagree.
  const wrongEdge=replaceBody(Buffer.of(5,0,7,2,7,3));
  theory.read(wrongEdge); writeFileSync(output,wrongEdge); pin(name,"tagged-unary",1);
  if (jar) run(java,["-jar",jar,"check"],wrongEdge,1);
}
const singleton=prop+"term a: wff;\n";
buildSource(singleton+"theorem id: $ a $ > $ a $;\n",singleton+"pub theorem id (x:$ a $): $ a $ = 'x;\n");
const bare=await inspect("id","tagged-unary","tagged-empty-prefix");
assert.equal(bare.sizes.length,1);
const dup=singleton+"axiom first: $ a $;\naxiom second: $ a $;\n";
buildSource(dup+"theorem pick: $ a $;\n",dup+"pub theorem pick: $ a $ = 'second;\n");
const chosen=await inspect("pick","tagged-unary","tagged-distinct-axioms");
const dupModel=await readPublic(build,readFileSync(spec),Buffer.from("pick"));
assert.equal(erase(instantiateTagged(dupModel,chosen.bytes)).last(null)(x=>x)(0)("first")("second"),"second");

const atoms=prop+"term a: wff;\nterm b: wff;\naxiom seed: $ a $;\n";
buildSource(atoms+"axiom lift: $ a $ > $ b $;\ntheorem mapped: $ a $ > $ b $;\ntheorem discard: $ b $ > $ a $;\n",
  atoms+"axiom lift (_h:$ a $): $ b $;\ntheorem local (h:$ a $): $ b $ = '(lift h);\n"+
  "pub theorem mapped (h:$ a $): $ b $ = '(local h);\npub theorem discard (_h:$ b $): $ a $ = 'seed;\n");
writeFileSync(modelPath,groundChainModel(2,7));
const mapped=await inspect("mapped","ground-unary","realized-private-call");
assert.equal(erase(mapped.bytes).last(19)(null),19);
assert.equal(mapped.sizes.length,6);
const discard=await inspect("discard","ground-unary","realized-unused-premise");
assert.equal(erase(discard.bytes).last(null),7);
pin("mapped","ground-unary",1);
const malformed=Buffer.from(groundChainModel(2,7)); malformed[layout(malformed)[0].start]=5;
writeFileSync(modelPath,malformed); compile("discard","ground-unary","wasm",1);
assert.deepEqual(readFileSync(output),discard.bytes);

buildSource(prop+"term z: wff;\naxiom law: $ z $;\ntheorem via (A:wff): $ A $ > $ A $ > $ A $;\n",
  prop+"term z: wff;\naxiom law: $ z $;\ntheorem pick (A:wff) (_x:$ A $) (y:$ A $): $ A $ = 'y;\n"+
  "pub theorem via (A:wff) (l:$ A $) (r:$ A $): $ A $ = '(pick l r);\n");
const via=await inspect("via","nonbinding","irrelevant-axiom-private-choice");
assert.equal(via.sizes.length,1);
assert.equal(erase(via.bytes).last("carrier")("predicate")("A")("left")("right"),"right");

for (const [arity,calls] of (large ? [[2,2],[8,2],[16,2],[8,4],[8,8]] : [[4,2]])) {
  const wide = "theorem wide (A:wff) "+repeat(arity,i =>
    "("+(i === arity-1 ? "h" : "_h")+i+":$ A $)").join(" ")+": $ A $ = '(step h"+(arity-1)+");\n";
  let chain = "h";
  for (let j=0; j<calls; ++j) chain="(wide "+"h ".repeat(arity-1)+chain+")";
  buildSource(prop+"axiom step (A:wff): $ A $ > $ A $;\n"+small,
    prop+"axiom step (A:wff) (_h:$ A $): $ A $;\n"+wide+
    "pub theorem id (A:wff) (h:$ A $): $ A $ = '"+chain+";\n");
  await inspect("id","nonbinding","arity-"+arity+"-calls-"+calls);
}

// A valid XPR7 for the wrong public judgment and every malformed variant must fail.
const fixtures = join(here,"fixtures/projections");
writeFileSync(spec,readFileSync(fixtures+".mm0")); writeFileSync(proof,readFileSync(fixtures+".mmb"));
const good = (await inspect("second","projection","public-control")).bytes;
pin("first","projection",1);
writeFileSync(output,Buffer.concat([header.subarray(0,-1),Buffer.of(13,10),good.subarray(header.length)]));
pin("second","projection");
for (const bad of [good.subarray(0,-1),Buffer.concat([good,Buffer.of(0)])]) {
  writeFileSync(output,bad); pin("second","projection",1);
}
writeFileSync(output,good);
writeFileSync(spec,readFileSync(spec,"utf8").replace("> $ P $;","> $ Q $;"));
compile("second","projection","wasm",1);
assert.deepEqual(readFileSync(output),good);
writeFileSync(spec,prop+"theorem gap (A:wff): $ A $;\n"+small);
writeFileSync(script,prop+"pub theorem gap (A:wff): $ A $;\n"+smallProof);
run(process.env.MM0RS || "mm0-rs",["compile","--strip",script,proof]);
compile("id","nonbinding","wasm",1);
assert.deepEqual(readFileSync(output),good);
if (process.argv.includes("--all-chains")) {
  for (let k=1; k<=255; ++k) {
    if (testedLengths.has(k)) continue;
    const chain=chainSources(k); buildSource(chain.spec,chain.script);
    await checkChain(k);
  }
  assert.equal(testedLengths.size,255);
}
writeFileSync(join(work,"timings.tsv"),times.join("\n")+"\n");
console.log("Verified certificates and comparison fixtures in "+work);
