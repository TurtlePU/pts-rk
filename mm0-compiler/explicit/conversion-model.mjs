// Optional ordinary PTS interpretation. Only this output opens transparent
// macros. The compact recipient matches their templates against existing DAGs.
import {verifyExplicit} from "../verification.mjs";
import {pinConversion} from "./conversion.mjs";
import {materializeScoped} from "./scoped-model.mjs";

export function openConversion(state) {
  const {model,rows}=state, {expr}=model;
  const opened=rows.map(row=>{
    const dummies=[...row.dummies], memo=new Map();
    function expand(e) {
      if(e.head<0) return e;
      if(memo.has(e)) return memo.get(e);
      const op=model.ops[e.head], xs=e.args.map(expand);
      let value;
      if(!op.def) value=expr.intern(e.head,xs);
      else {
        const image=new Map(), args=[...xs];
        for (const sort of op.dummies) { args.push(expr.parameter(row.formals.length+dummies.length)); dummies.push(sort); }
        function substitute(t) {
          if(t.head<0) return args[-1-t.head];
          if(!image.has(t)) image.set(t,expr.intern(t.head,t.args.map(substitute)));
          return image.get(t);
        }
        value=expand(substitute(op.body));
      }
      memo.set(e,value); return value;
    }
    const hyps=row.hyps.map(expand), goal=expand(row.goal);
    const steps=row.steps.map(p=>({...p,goal:expand(p.goal),args:p.args?.map(expand)}));
    return {...row,dummies,hyps,goal,steps};
  });
  return {model:{...model,rows:opened.filter(r=>r.kind!==14)},rows:opened};
}
export function instantiateConversion(pub,bytes,expected) {
  const state=pinConversion(pub,bytes,expected); verifyExplicit(bytes);
  const {model,rows}=openConversion(state);
  return materializeScoped(model,rows);
}
