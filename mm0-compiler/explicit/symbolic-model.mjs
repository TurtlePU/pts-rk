// Optional ordinary PTS telescope for inspecting a checked symbolic proof.
// Materializing the expanded statement is outside the compact file bound.
import {verifyExplicit} from "../verification.mjs";
import {apply,arrow,close,lam,Library,pi,universe,variable} from "./xpr.mjs";
import {interpretSymbolic,pinSymbolic} from "./symbolic.mjs";

export function instantiateSymbolic(model,bytes) {
  const rows=pinSymbolic(model,bytes);
  verifyExplicit(bytes);
  const vars=[],carriers=[],families=[],laws=new Map();
  function bind(t) { const x=variable(t); vars.push(x); return x; }
  for (const [i,s] of model.sorts.entries()) {
    carriers.push(bind(universe(0)));
    if (s&4) families[i]=bind(arrow(carriers[i],universe(i)));
  }
  const ops=model.ops.map(o=>{
    const f=bind(o.args.reduceRight((t,s)=>arrow(carriers[s],t),carriers[o.sort]));
    return (...args)=>apply(f,...args);
  });
  function scope(row) {
    const actuals=row.params.map(s=>variable(carriers[s])), vals=new Map();
    for (const e of row.schema)
      vals.set(e,e.head<0?actuals[-1-e.head]:ops[e.head](...e.args.map(x=>vals.get(x))));
    function holds(e) {
      const s=e.head<0?row.params[-1-e.head]:model.ops[e.head].sort;
      return apply(families[s],vals.get(e));
    }
    const hs=row.hyps.map(h=>variable(holds(h))), domain=[...actuals,...hs];
    return {actuals,hs,domain,statement:close(domain,holds(row.goal),pi)};
  }
  for (const r of rows) if (r.kind===2) {
    const law=bind(scope(r).statement);
    laws.set(r.public,(args,ps)=>apply(law,...args,...ps));
  }
  const {actuals,hs,domain,statement}=scope(rows.at(-1));
  const body=interpretSymbolic(rows,ops,laws,actuals,hs), lib=new Library();
  lib.add(close(vars,close(domain,body,lam),lam),close(vars,statement,pi).term);
  return lib.encode();
}
