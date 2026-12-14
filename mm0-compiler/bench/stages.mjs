// Isolated production stages and a separate, untimed operation census.
import assert from "node:assert/strict";
import {readFileSync, writeFileSync} from "node:fs";
import {join} from "node:path";
import {execFileSync} from "node:child_process";
import {compileConversion, definitionInterpretation, pinConversion} from "../explicit/conversion.mjs";
import {sourceRows} from "../explicit/conversion-source.mjs";
import {resolvePublic, symbolicPublic} from "../explicit/symbolic-public.mjs";
import {layout} from "../explicit/xpr.mjs";
import {readNat} from "../nat.mjs";
import {readBounded, releaseLimits} from "../verification.mjs";
import {run} from "../../explicit/tools/run.mjs";
import {replaceLast} from "../tests/mmb-program.mjs";
import {shortCalls, shiftedUnfoldings, wideUnfoldings} from "../tests/fixtures/cost-families.mjs";

const [mode, ...args] = process.argv.slice(2);
const limits = releaseLimits();
const source = path => readBounded(path, limits.input);
const target = path => readBounded(path, limits.output);
const spans = {};
function timed(key, f) {
  const start = process.hrtime.bigint();
  const result = f();
  spans[key] = Number(process.hrtime.bigint() - start);
  return result;
}
function publicModel(spec, name) {
  return timed("public", () => symbolicPublic(resolvePublic(spec).bytes, name, true, true));
}

function makeFixture(dir, family, width, repeats) {
  const {decl, commands} = family === "short" ? shortCalls(repeats)
    : family === "wide" ? wideUnfoldings(width,repeats) : shiftedUnfoldings(width,repeats);
  const statement = "theorem result (h:$ g $): $ g $";
  const script = join(dir, "proof.mm1"), base = join(dir, "seed.mmb");
  writeFileSync(join(dir,"public.mm0"), decl+statement+";");
  writeFileSync(script, decl+"pub "+statement+" = 'h;");
  execFileSync(process.env.MM0RS || "mm0-rs", ["compile","--strip","-W",script,base], {stdio:"pipe"});
  writeFileSync(join(dir,"proof.mmb"), replaceLast(readFileSync(base),commands));
}

function prefixSizes(model, mmb) {
  let assertions = 0, packets = 0, P = 0, schemaWords = 0, M = 1, Mr = 1;
  for (const r of sourceRows(mmb)) {
    ++packets;
    P += r.program?.length ?? 0;
    schemaWords += (r.body ?? r.schema ?? []).length;
    if (r.schema || r.body) {
      const size = 8+r.end-r.begin; // eight-byte table entry plus descriptors and the physical unifier
      if (r.schema) M = Math.max(M,size);
      Mr = Math.max(Mr,size);
    }
    if ((r.kind === 2 || r.kind === 6) && assertions++ === model.wanted) return {packets,P,schemaWords,M,Mr};
  }
  throw new Error("Missing public theorem");
}

async function audit(spec, path, name, pinPath, certificate, counter) {
  const pub = publicModel(spec,name), mmb = source(path), pin = source(pinPath), cert = target(certificate);
  let cost, replay;
  const output = compileConversion(pub,mmb,pin,x => { cost = x; });
  assert.ok(output.equals(cert));
  const entries = layout(cert);
  pinConversion(pub,cert,pin,entries,x => { replay = x; });
  assert.deepEqual(cost.scans,replay);
  const sizes = prefixSizes(pub,mmb);
  assert.equal(sizes.P,cost.P);
  const sizesOf = entries.map(e => e.end-e.classifier);
  const largest = sizesOf.reduce((a,b) => Math.max(a,b),0);
  assert.ok(largest <= 35 && cert.length <= 112 + 100*cost.physical + 198*cost.P);
  assert.equal(cost.proofBytes+cost.declarationBytes,cert.length);

  // Count actual statement lookups in a diagnostic copy of the Wasm kernel.
  // Charge the serialized classifier width at each lookup. The stock kernel
  // stores decoded terms. Its structural comparisons are counted separately.
  const reads = new Map();
  const {instance} = await WebAssembly.instantiate(readFileSync(counter), {
    stdin: {read() { throw new Error("Unexpected stdin read"); }},
    work: {lookup(index) {
      const i = Number(index);
      assert.ok(i >= 0 && i < entries.length);
      reads.set(i,(reads.get(i) ?? 0)+1);
    }},
  });
  assert.equal(run(instance.exports,"check",cert),1);
  // In the four emitted entry shapes a global proof citation is the first
  // instruction. Global names in raw lambdas or classifiers are only scoped.
  const wire = new Map();
  let inline = 0, paths = 0;
  for (const e of entries) {
    assert.equal(e.uses,0);
    inline += e.annotations; paths += e.paths;
    if (cert[e.start] === 5) {
      const [index] = readNat(cert,e.start+1), i = Number(index);
      wire.set(i,(wire.get(i) ?? 0)+1);
    }
  }
  assert.deepEqual(reads,wire);
  let lookups = 0, lookupBytes = 0, repeatedBytes = 0;
  for (const [i,n] of reads) {
    lookups += n; lookupBytes += n*sizesOf[i]; repeatedBytes += (n-1)*sizesOf[i];
  }
  return {...sizes, ...cost.scans, D:cost.D, wireDirectory:cost.physical, proofBytes:cost.proofBytes,
    declBytes:cost.declarationBytes, entries:entries.length, finalBytes:sizesOf.at(-1), largest, inline, paths,
    lookups, distinctSlots:reads.size, lookupBytes, repeatedBytes,
    weakeningVisits:Number(instance.exports.weakeningVisits.value),
    substitutionVisits:Number(instance.exports.substitutionVisits.value)};
}

if (mode === "fixture") {
  const [dir,family,width,repeats] = args;
  makeFixture(dir,family,Number(width),Number(repeats));
} else if (mode === "audit") {
  console.log(JSON.stringify(await audit(...args)));
} else if (mode === "recipient") {
  // This process gets the recipient's inputs only.
  const [spec,name,pinPath,certificate] = args;
  const bytes = target(certificate), pin = source(pinPath);
  const entries = timed("layout",() => layout(bytes)), model = publicModel(spec,name);
  timed("replay",() => pinConversion(model,bytes,pin,entries));
  console.log(JSON.stringify(spans));
} else {
  assert.ok(mode === "pin" || mode === "producer");
  const [spec,mmb,name,pinPath,certificate] = args;
  const proof = source(mmb), model = publicModel(spec,name);
  if (mode === "pin") writeFileSync(pinPath, timed("interpretation",() => definitionInterpretation(model,proof)));
  else {
    const pin = source(pinPath);
    const bytes = timed("emit",() => compileConversion(model,proof,pin));
    timed("selfReplay",() => pinConversion(model,bytes,pin));
    writeFileSync(certificate,bytes);
  }
  console.log(JSON.stringify(spans));
}
