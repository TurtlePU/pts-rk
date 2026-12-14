// Independent arbitrary-model witness, written in ordinary annotated PTS-rk.
// The stock elaborator guarantees that its result erases to this very term.
import {execFileSync} from "node:child_process";
import {readFileSync, writeFileSync} from "node:fs";
import {fileURLToPath, pathToFileURL} from "node:url";
import {kernel, run} from "../../explicit/tools/run.mjs";
import {app, arrow, encode, lam, pi, u0} from "./target.mjs";
import {chainClassifier, chainOrder} from "../explicit/chain.mjs";
import {expectedClassifier} from "../explicit/compiler.mjs";
import {readPublic} from "../explicit/public.mjs";
import {header, layout} from "../explicit/xpr.mjs";
import {encodeNat} from "../nat.mjs";
import {certificateLimit, verificationLimits, verifyExplicit} from "../verification.mjs";

export function chainMapInput(model, compact=chainClassifier(model), original=expectedClassifier(model,"nonbinding")) {
  const indices = chainOrder(model), k = indices.length-1;
  const axioms = model.rows.slice(0,model.wanted).filter(r => r.kind === 2);
  const mentioned = new Set(indices), rules = new Map();
  for (const r of axioms) for (const t of [...r.hyps,r.goal]) mentioned.add(t.head);
  const context = [["W",u0],["Pr",arrow("W",u0)]];
  for (const i of model.ops.keys()) if (mentioned.has(i)) context.push(["c"+i,"W"]);
  const proposition = i => app("Pr","c"+i);
  const key = (from,to) => [from,to].join("/");
  for (const row of axioms) {
    const from = row.hyps[0]?.head, to = row.goal.head, name = "rule"+rules.size;
    if (rules.has(key(from,to))) continue;
    rules.set(key(from,to),name);
    context.push([name,from === undefined ? proposition(to) : arrow(proposition(from),proposition(to))]);
  }
  const types = indices.map((_,i) => "T"+i), params = types.map(t => [t,u0]);
  const maps = indices.map((a,i) => ["m"+i,arrow(proposition(a),types[i])]);
  const names = maps.map(([v]) => v), shift = xs => [...xs.slice(1),xs.at(-1)];
  const selector = pi(params,u0), select = lam(params,types[0]);
  const next = lam([["u",selector],...params],app("u",...shift(types)));
  const lifted = u => pi([...params,...maps],app(u,...types));
  const P = lam([["u",selector]],lifted("u"));
  const seed = lam([...params,...maps],app(names[0],rules.get(key(undefined,indices[0]))));
  const advance = indices.map((a,i) => i === k ? names[k] :
    lam([["a",proposition(a)]],app(names[i+1],app(rules.get(key(a,indices[i+1])),"a"))));
  const step = lam([["u",selector],["p",lifted("u")],...params,...maps],
                   app("p",...shift(types),...advance));
  const atoms = indices.map(proposition), ids = atoms.map(t => lam([["a",t]],"a"));
  const result = app("proof",selector,P,next,step,select,seed,...atoms,...ids);
  const statement = pi([["proof",compact]],original);
  const term = lam([["proof",compact],...context],result);
  return Buffer.concat([encode(term),encode(statement)]);
}

// Put the checked map and its application in the same file as the iterator.
// Its last literal classifier is precisely the one reconstructed by nonbinding.
export function specialize(model, iterator, maxBytes=certificateLimit) {
  const compact = chainClassifier(model), original = expectedClassifier(model,"nonbinding");
  const entries = layout(iterator), end = entries.at(-1);
  if (!iterator.subarray(end.classifier,end.end).equals(compact)) throw new Error("Wrong chain length");
  const limits = verificationLimits();
  verifyExplicit(iterator,limits);
  const pages = `--wasm-max-mem-pages=${limits.memoryMiB*16}`;
  let map;
  try {
    map = execFileSync(process.execPath,[pages,fileURLToPath(import.meta.url),"--elaborate-map"],{
      input:chainMapInput(model,compact,original),maxBuffer:maxBytes,timeout:limits.timeoutMs
    });
  } catch (e) {
    if (e.code === "ENOBUFS") throw new Error("Specialization map exceeds the output budget");
    throw e;
  }
  const file = linkMap(iterator,map,original);
  if (file.length > maxBytes) throw new Error("Complete specialization exceeds the output budget");
  if (file.length <= certificateLimit) verifyExplicit(file,limits);
  else {
    const runner = fileURLToPath(new URL("../../explicit/tools/run.mjs",import.meta.url));
    execFileSync(process.execPath,[pages,runner,"check"],{input:file,timeout:limits.timeoutMs});
  }
  return {file,map};
}

export function linkMap(iterator,map,original) {
  const entries = layout(iterator), maps = layout(map), count = entries.length;
  if (maps.length !== 1) throw new Error("Expected one entry in the specialization map");
  return Buffer.concat([header,encodeNat(count+2),iterator.subarray(entries[0].start),
    map.subarray(maps[0].start),Buffer.of(5),encodeNat(count-1),Buffer.of(7),encodeNat(count),
    Buffer.of(8),original]);
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  const [build,spec,theorem,cert,out,budget="1",...extra] = process.argv.slice(2);
  if (build === "--elaborate-map" && !spec) {
    process.stdout.write(run(await kernel("elaborator"),"elaborate",readFileSync(0)));
  } else {
    if (!out || extra.length || !/^[1-9][0-9]*$/.test(budget) || Number(budget)>2047)
      throw new Error("Usage: node chain-specialization.mjs BUILD SPEC.mm0 THEOREM CHAIN.xpr NEW-OUTPUT.xpr [MAX-OUTPUT-MiB]");
    const model = await readPublic(build,readFileSync(spec),Buffer.from(theorem));
    const {file} = specialize(model,readFileSync(cert),Number(budget)*1024*1024);
    writeFileSync(out,file,{flag:"wx"});
  }
}
