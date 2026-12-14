// Optional export of the ordinary model telescope. The published certificate
// is already sufficient for verification. This export references its actual
// checked selectors, including any earlier private globals they use.
import {readFileSync,writeFileSync} from "node:fs";
import {pathToFileURL} from "node:url";
import {encodeNat} from "../nat.mjs";
import {verifyExplicit} from "../verification.mjs";
import {pinChainCuts,selector} from "./chain-cuts.mjs";
import {apply,arrow,close,globalRef,header,lam,layout,Library,pi,universe,variable} from "./xpr.mjs";

export function instantiateCuts(model, source) {
  const entries = layout(source), cuts = pinChainCuts(model,source,entries);
  verifyExplicit(source);
  const W = variable(universe(0)), Pr = variable(arrow(W,universe(0)));
  const constants = model.ops.map(() => variable(W)), atoms = constants.map(c => apply(Pr,c));
  const laws = new Map(), params = [W,Pr,...constants];
  for (let i=0; i<model.wanted; ++i) {
    const row = model.rows[i];
    if (row.kind !== 2) continue;
    const goal = atoms[row.goal.head];
    const v = variable(row.hyps.length ? arrow(atoms[row.hyps[0].head],goal) : goal);
    params.push(v); laws.set(i,v);
  }
  let index = entries.length-cuts.reduce((n,c) => n+Math.max(1,c.slots.length),0);
  let result;
  for (const [j,{from,at,slots}] of cuts.entries()) {
    const T = from === undefined ? atoms[at] : arrow(atoms[from],atoms[at]);
    const q = arity => globalRef(index++,selector(Number(j !== 0),arity).type);
    let value = slots.length ? apply(q(1),T,laws.get(slots[0])) : apply(q(0),T);
    for (let k=1; k<slots.length; ++k) value = apply(q(2),T,value,laws.get(slots[k]));
    result = j ? apply(value,result) : value;
  }
  const last = new Library();
  last.add(close(params,result,lam),close(params,atoms[model.rows[model.wanted].goal.head],pi).term);
  const tail = last.encode();
  const linked = Buffer.concat([header,encodeNat(entries.length+1),source.subarray(entries[0].start),
                                tail.subarray(layout(tail)[0].start)]);
  verifyExplicit(linked);
  return linked;
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  const [build,spec,name,input,out,...extra] = process.argv.slice(2);
  if (!out || extra.length) throw new Error("Usage: node instantiate-cuts.mjs BUILD SPEC.mm0 THEOREM CUTS.xpr NEW-OUTPUT.xpr");
  const {readPublic} = await import("./public.mjs");
  const model = await readPublic(build,readFileSync(spec),Buffer.from(name));
  writeFileSync(out,instantiateCuts(model,readFileSync(input)),{flag:"wx"});
}
