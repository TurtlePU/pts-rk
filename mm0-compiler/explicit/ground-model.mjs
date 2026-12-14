// Specialize an actual checked ground file to the ordinary MM0 model
// telescope. This optional, tree-sized output is useful for differential tests.
import {readFileSync,writeFileSync} from "node:fs";
import {pathToFileURL} from "node:url";
import {verifyExplicit} from "../verification.mjs";
import {erase} from "./erase.mjs";
import {pinGroundCalls,privateArrows} from "./ground-calls.mjs";
import {apply,arrow,close,lam,layout,Library,pi,universe,variable} from "./xpr.mjs";

const box = x => _ => x;
const identity = x => x;

// Each concrete axiom receives its operands in MM0 declaration order.
// Defaults give a projection from an encoded atom. The public derivation of
// each default uses only earlier defaults and needs no private proof input.
export function interpretGround(model,bytes,laws,inputs) {
  const entries=layout(bytes), theory=pinGroundCalls(model,bytes,entries);
  verifyExplicit(bytes);
  const defaults=new Map(), slots=new Map();
  for (const [a,r] of theory.reasons) {
    const value=r.hyp!==undefined ? inputs[r.hyp] :
      laws.get(r.law)(model.rows[r.law].hyps.map(h=>defaults.get(h.head)));
    defaults.set(a,value);
  }
  const atoms=new Map(theory.atoms.map((t,i)=>[t.id,i]));
  for (const t of [...theory.suffixes,...privateArrows(theory,bytes,entries)]) {
    slots.set(t.pack,box);
    slots.set(t.open,q=>q(box(identity)));
  }
  for (const [i,{index,type}] of theory.laws) {
    const hyps=model.rows[i].hyps;
    if (hyps.some(h=>!defaults.has(h.head))) { slots.set(index,identity); continue; }
    function wrap(t,previous) {
      if (!t.domain) {
        const args=[];
        for (let p=previous;p;p=p.previous) args.push(p.value);
        return box(laws.get(i)(args.reverse()));
      }
      return box(p=>wrap(t.tail,{value:p(defaults.get(atoms.get(t.domain.id))),previous}));
    }
    slots.set(index,wrap(type,null));
  }
  theory.hypotheses.forEach((id,i)=>slots.set(id,box(inputs[i])));
  const goal=model.rows[model.wanted].goal.head;
  return erase(bytes,slots).last(defaults.get(goal));
}

export function instantiateGround(model,bytes) {
  const W=variable(universe(0)), Pr=variable(arrow(W,universe(0)));
  const constants=model.ops.map(()=>variable(W)), atoms=constants.map(x=>apply(Pr,x));
  const params=[W,Pr,...constants], laws=new Map(), row=model.rows[model.wanted];
  for (let i=0;i<model.wanted;++i) {
    const law=model.rows[i];
    if (law.kind!==2) continue;
    const type=law.hyps.reduceRight((t,h)=>arrow(atoms[h.head],t),atoms[law.goal.head]);
    const v=variable(type); params.push(v);
    laws.set(i,xs=>xs.reduce((f,x)=>apply(f,x),v));
  }
  const inputs=row.hyps.map(h=>variable(atoms[h.head]));
  params.push(...inputs);
  const value=interpretGround(model,bytes,laws,inputs), lib=new Library();
  lib.add(close(params,value,lam),close(params,atoms[row.goal.head],pi).term);
  const result=lib.encode();
  verifyExplicit(result);
  return result;
}

if (process.argv[1] && import.meta.url===pathToFileURL(process.argv[1]).href) {
  const [build,spec,name,input,out,...extra]=process.argv.slice(2);
  if (!out || extra.length) throw new Error("Usage: node ground-model.mjs BUILD SPEC.mm0 THEOREM PROOF.xpr OUTPUT.xpr");
  const {readPublic}=await import("./public.mjs");
  const model=await readPublic(build,readFileSync(spec),Buffer.from(name));
  writeFileSync(out,instantiateGround(model,readFileSync(input)),{flag:"wx"});
}
