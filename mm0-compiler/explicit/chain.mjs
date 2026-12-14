import {apply, arrow, close, lam, Library, pi, rawBytes, universe, variable} from "./xpr.mjs";
import {binaryRows, replay} from "./nonbinding.mjs";

function check(ok, message) { if (!ok) throw new Error(message); }

// Trace the unique incoming path to the selected atom. Other components and
// outgoing branches do not change this theorem's public interface.
export function chainOrder(model) {
  const rows = model.rows.slice(0,model.wanted+1), goal = rows.at(-1);
  check(model.sorts.length === 1 && model.sorts[0] === 6 && model.ops.every(o => !o.args.length) &&
        !goal.params.length && !goal.hyps.length, "Expected a closed theorem about ground atoms");
  const incoming = new Map();
  for (const row of rows.filter(r => r.kind === 2)) {
    check(!row.params.length && row.hyps.length <= 1, "Expected a ground chain axiom");
    const vertex = row.goal.head;
    if (!incoming.has(vertex)) incoming.set(vertex,[]);
    incoming.get(vertex).push(row.hyps[0]?.head);
  }
  const seen = new Set(), path = [];
  for (let at=goal.goal.head; at !== undefined;) {
    check(!seen.has(at), "Cycle on the selected chain");
    const options = incoming.get(at);
    check(options?.length === 1, "Each selected chain vertex needs one incoming axiom");
    seen.add(at); path.push(at); [at] = options;
  }
  return path.reverse();
}

// A retained unary proof has precisely one origin: the seed or a premise.
// Summarize earlier lemmas as distances, without expanding repeated calls.
function proofDistance(model, bytes, path) {
  const {rows,selected} = binaryRows(model,bytes), paths = new Map(), summaries = [];
  const live = new Set([selected]);
  for (let i=selected; i>=0; --i) {
    if (!live.has(i) || rows[i].kind === 2) continue;
    check(!rows[i].params.length && rows[i].hyps.length <= 1, "Expected a ground unary lemma");
    const calls = [];
    let node = replay(model,rows,i,bytes).root;
    while (node.hypothesis === undefined) {
      check(node.premises.length <= 1, "Expected a ground unary call");
      calls.push(node.callee); live.add(node.callee);
      if (!node.premises.length) break;
      node = node.premises[0];
    }
    paths.set(i,{calls,hypothesis:node.hypothesis});
  }
  for (let i=0; i<=selected; ++i) {
    if (!live.has(i)) continue;
    const row = rows[i], premise = row.hyps[0];
    let local = Boolean(premise), origin = premise?.head ?? row.goal.head, steps = local ? 1 : 0;
    if (row.kind !== 2) {
      const {calls,hypothesis} = paths.get(i);
      local = hypothesis !== undefined; steps = 0;
      for (const callee of calls.reverse()) {
        const action = summaries[callee];
        if (!action.local) { local = false; origin = action.origin; steps = 0; }
        // Off-path proofs can circulate in unrelated cycles and be discarded
        // by a lemma. A kept path of this length can never prove our goal.
        steps = Math.min(path.length,steps+action.steps);
      }
    }
    summaries[i] = {local,origin,steps};
  }
  const {local,origin,steps} = summaries[selected];
  check(!local && origin === path[0] && steps === path.length-1, "Source calls do not realize the selected chain");
  return steps;
}

function signature() {
  const X = variable(universe(1)), P = variable(arrow(X,universe(2)));
  const endo = arrow(X,X), s = variable(endo);
  const action = f => {
    const v = variable(X);
    return pi(v,arrow(apply(P,v),apply(P,apply(f,v))));
  };
  const h = variable(action(s)), x = variable(X), z = variable(apply(P,x));
  return {X,P,s,h,x,z,endo,action};
}

// (λg. λv. g(g v)) f contains the previous power f just once.
function digit({X,s,endo}, bit, f) {
  const g = variable(endo), v = variable(X), twice = apply(g,apply(g,v));
  return apply(lam(g,lam(v,bit ? apply(s,twice) : twice)),f);
}

function squareAction(bit) {
  const sig = signature(), {X,P,s,h,endo,action} = sig;
  const g = variable(endo), hg = variable(action(g)), v = variable(X), p = variable(apply(P,v));
  const gv = apply(g,v), twice = apply(hg,gv,apply(hg,v,p));
  const proof = bit ? apply(h,apply(g,gv),twice) : twice;
  const params = [X,P,s,h,g,hg];
  return {value:close([...params,v,p],proof,lam), type:close(params,action(digit(sig,bit,g)),pi)};
}

function iterate(steps, library) {
  const sig = signature(), {X,P,s,h,x,z} = sig, params = [X,P,s,h,x,z];
  let f = s, evidence = h;
  const helpers = new Map();
  for (const b of steps.toString(2).slice(1)) {
    const bit = b === "1";
    if (library) {
      if (!helpers.has(bit)) {
        const {value,type} = squareAction(bit);
        helpers.set(bit,library.add(value,type.term));
      }
      evidence = apply(helpers.get(bit),X,P,s,h,f,evidence);
    }
    f = digit(sig,bit,f);
  }
  const type = close(params,steps ? apply(P,apply(f,x)) : apply(P,x),pi);
  if (library) library.add(close(params,steps ? apply(evidence,x,z) : z,lam),type.term);
  return type.term;
}

export function chainClassifier(model) {
  return rawBytes(iterate(chainOrder(model).length-1));
}

export function compileChain(model, bytes) {
  const steps = proofDistance(model,bytes,chainOrder(model)), library = new Library();
  iterate(steps,library);
  return library.encode();
}
