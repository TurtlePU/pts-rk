// The compact certificate stores the expression and descriptors once. This
// optional interpretation opens its operands at the particular caller's atoms.
import {verifyExplicit} from "../verification.mjs";
import {apply,arrow,close,lam,Library,pi,universe,variable} from "./xpr.mjs";
import {pinSymbolic} from "./symbolic.mjs";

const atomSlots=ds=>ds.flatMap((d,i)=>d.atom?[i]:[]);
const selected=(ds,atoms,mask)=>atoms.filter(i=>ds[i].mask&mask);

function openRow(model,row,inputs,algebra) {
  const {operators,inhabitants,applyFamily,abstract}=algebra;
  const atoms=atomSlots(row.formals), base=new Map(atoms.map(i=>[i,inputs[i]]));
  const cache=new WeakMap();
  function name(slot,env) {
    if (env.has(slot)) return env.get(slot);
    const sort=row.dummies?.[slot-row.formals.length];
    if (!inhabitants.has(sort)) throw new Error("Missing declared inhabitant for proof dummy");
    return inhabitants.get(sort);
  }
  function operands(ds,es,env,keep) {
    const bound=atomSlots(ds), values=[];
    ds.forEach((d,i)=>{
      if (d.atom) {
        if (d.mask&keep) values.push(name(-1-es[i].head,env));
      } else {
        const slots=selected(ds,bound,d.mask);
        if (!slots.length) values.push(value(es[i],env));
        else values.push(abstract(slots.map(j=>ds[j].sort),xs=>{
          const inner=new Map(env);
          slots.forEach((j,k)=>inner.set(-1-es[j].head,xs[k]));
          return value(es[i],inner);
        }));
      }
    });
    return values;
  }
  function value(e,env) {
    let memo=cache.get(env);
    if (!memo) cache.set(env,memo=new Map());
    if (memo.has(e)) return memo.get(e);
    let v;
    if (e.head<0) {
      const i=-1-e.head, d=row.formals[i];
      v=!d || d.atom ? name(i,env) :
        applyFamily(inputs[i],selected(row.formals,atoms,d.mask).map(j=>name(j,env)));
    } else {
      const op=model.ops[e.head];
      v=operators[e.head](operands(op.formals,e.args,env,op.result.mask));
    }
    memo.set(e,v); return v;
  }
  return {value:e=>value(e,base), actuals:(ds,es)=>operands(ds,es,base,-1n)};
}

export function interpretScoped(model,rows,algebra,inputs,hypotheses) {
  if (!model.scoped) throw new Error("Expected scoped interpretation");
  function run(i,env,hs) {
    const row=rows[i];
    if (env.length!==row.formals.length || hs.length!==row.hyps.length) throw new Error("Wrong model arity");
    if (row.kind===2) return algebra.laws.get(row.public)(env,hs);
    const scope=openRow(model,row,env,algebra), proofs=[];
    for (const p of row.steps) {
      if (p.h!==undefined) proofs.push(hs[p.h]);
      else if (p.cast!==undefined) proofs.push(proofs[p.cast]);
      else proofs.push(run(p.callee,scope.actuals(rows[p.callee].formals,p.args),p.premises.map(j=>proofs[j])));
    }
    return proofs[row.last ?? (proofs.length-1)];
  }
  return run(rows.length-1,inputs,hypotheses);
}

export function instantiateScoped(model,bytes) {
  if (!model.scoped) throw new Error("Expected scoped interpretation");
  const rows=pinSymbolic(model,bytes);
  verifyExplicit(bytes);
  return materializeScoped(model,rows);
}

export function materializeScoped(model,rows) {
  const vars=[],carriers=[],families=[],inhabitants=new Map(),laws=new Map();
  function bind(t) { const x=variable(t); vars.push(x); return x; }
  for (const [s,flags] of model.sorts.entries()) {
    carriers[s]=bind(universe(0));
    if (flags&4) families[s]=bind(arrow(carriers[s],universe(s)));
  }
  function domain(ds,atoms,d) {
    return d.atom ? carriers[d.sort] : selected(ds,atoms,d.mask)
      .reduceRight((t,i)=>arrow(carriers[ds[i].sort],t),carriers[d.sort]);
  }
  const operators=model.ops.map(op=>{
    if (op.def) return null;
    const atoms=atomSlots(op.formals), ds=op.formals.filter(d=>!d.atom || (d.mask&op.result.mask));
    const f=bind(ds.reduceRight((t,d)=>arrow(domain(op.formals,atoms,d),t),carriers[op.sort]));
    return xs=>apply(f,...xs);
  });
  const algebra={operators,inhabitants,laws,applyFamily:(f,xs)=>apply(f,...xs),
    abstract:(ss,body)=>{ const xs=ss.map(s=>variable(carriers[s])); return close(xs,body(xs),lam); }};
  function clause(row) {
    const atoms=atomSlots(row.formals), inputs=row.formals.map(d=>variable(domain(row.formals,atoms,d)));
    const scope=openRow(model,row,inputs,algebra);
    function holds(e) {
      const s=e.head<0?row.params[-1-e.head]:model.ops[e.head].sort;
      return apply(families[s],scope.value(e));
    }
    const hypotheses=row.hyps.map(e=>variable(holds(e))), locals=[...inputs,...hypotheses];
    return {inputs,hypotheses,locals,type:close(locals,holds(row.goal),pi)};
  }
  for (let i=0;i<model.wanted;++i) if (model.rows[i].kind===2) {
    const law=bind(clause(model.rows[i]).type);
    laws.set(i,(xs,hs)=>apply(law,...xs,...hs));
  }
  for (const [s,flags] of model.sorts.entries())
    if (!(flags&10)) inhabitants.set(s,bind(carriers[s]));
  const {inputs,hypotheses,locals,type}=clause(model.rows[model.wanted]);
  const body=interpretScoped(model,rows,algebra,inputs,hypotheses), lib=new Library();
  lib.add(close(vars,close(locals,body,lam),lam),close(vars,type,pi).term);
  return lib.encode();
}
