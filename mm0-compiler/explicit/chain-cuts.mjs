// The public interface uses one Church selector per axiom alternative. A
// binary selector compares the running choice with the next declaration.
import {binaryRows, replay} from "./nonbinding.mjs";
import {arrow, close, lam, layout, Library, pi, rawBytes, universe, variable} from "./xpr.mjs";

function check(ok, message) { if (!ok) throw new Error(message); }

export function chainCuts(model) {
  const goal = model.rows[model.wanted];
  check(model.sorts.length === 1 && model.sorts[0] === 6 && model.ops.every(o => !o.args.length) &&
        goal.kind === 6 && !goal.params.length && !goal.hyps.length, "Expected a closed ground chain theorem");
  const incoming = new Map();
  for (let i=0; i<model.wanted; ++i) {
    const row = model.rows[i];
    if (row.kind !== 2) continue;
    check(!row.params.length && row.hyps.length <= 1, "Expected ground facts and unary axioms");
    const at = row.goal.head;
    if (!incoming.has(at)) incoming.set(at,[]);
    incoming.get(at).push(i);
  }
  const cuts = [], seen = new Set();
  for (let at=goal.goal.head; at !== undefined;) {
    check(!seen.has(at), "Cycle on the selected chain");
    seen.add(at);
    const slots = incoming.get(at) ?? [];
    const from = slots.length ? model.rows[slots[0]].hyps[0]?.head : undefined;
    check(slots.every(i => model.rows[i].hyps[0]?.head === from), "Different predecessors on the selected chain");
    cuts.push({at,from,slots});
    at = from;
  }
  return cuts.reverse();
}

export function selector(rank, arity) {
  const X = variable(universe(rank));
  const args = Array.from({length:arity},() => variable(X));
  const type = pi(X,args.reduceRight(t => arrow(X,t),X)).term;
  return {type, choose: i => close([X,...args],args[i],lam)};
}

// The public prefix records the theorem ordinal and, for each cut, its
// conclusion, multiplicity and ordered source slots. All entries have type U0.
function signature(model, cuts) {
  const fields = [model.wanted];
  for (const {at,slots} of cuts) {
    fields.push(at,slots.length);
    for (const slot of slots) fields.push(slot);
  }
  return fields;
}

export function pinChainCuts(model, bytes, entries = layout(bytes)) {
  const cuts = chainCuts(model), fields = signature(model,cuts);
  const claims = [];
  for (const [j,{slots}] of cuts.entries()) {
    const rank = Number(j !== 0);
    claims.push(rawBytes(selector(rank,slots.length ? 1 : 0).type));
    for (let i=1; i<slots.length; ++i) claims.push(rawBytes(selector(rank,2).type));
  }
  check(entries.length >= fields.length+claims.length, "Missing public chain entries");
  for (const [i,n] of fields.entries()) {
    const e = entries[i];
    check(bytes.subarray(e.start,e.classifier-1).equals(rawBytes(universe(n).term)) &&
          bytes.subarray(e.classifier,e.end).equals(rawBytes(universe(0).term)), "Different public chain declarations");
  }
  for (const [i,type] of claims.entries()) {
    const e = entries[entries.length-claims.length+i];
    check(bytes.subarray(e.classifier,e.end).equals(type), "Different public chain selector");
  }
  return cuts;
}

// A private unary lemma either starts afresh or retains its premise. Keep
// its suffix of axiom calls as a concatenation tree. Empty branches disappear
// so expanding the final retained path takes one visit per call or fork.
function sourceSlots(model, bytes, limit) {
  const {rows,selected} = binaryRows(model,bytes), paths = new Map(), live = new Set([selected]);
  for (let i=selected; i>=0; --i) {
    if (!live.has(i) || rows[i].kind === 2) continue;
    check(!rows[i].params.length && rows[i].hyps.length <= 1, "Expected a ground unary lemma");
    const calls = [];
    let node = replay(model,rows,i,bytes).root;
    while (node.hypothesis === undefined) {
      check(node.premises.length <= 1,"Expected a unary call");
      calls.push(node.callee); live.add(node.callee);
      if (!node.premises.length) break;
      node = node.premises[0];
    }
    paths.set(i,{calls,local:node.hypothesis !== undefined});
  }
  const summaries = [];
  for (let i=0; i<=selected; ++i) {
    if (!live.has(i)) continue;
    if (rows[i].kind === 2) {
      summaries[i] = {local:rows[i].hyps.length !== 0, tree:rows[i].public};
      continue;
    }
    let {calls,local} = paths.get(i), tree;
    for (const callee of calls.reverse()) {
      const action = summaries[callee];
      if (!action.local) { local = false; tree = action.tree; }
      else if (action.tree !== undefined) tree = tree === undefined ? action.tree : [tree,action.tree];
    }
    summaries[i] = {local,tree};
  }
  const {local,tree} = summaries[selected], result = [], pending = [tree];
  check(!local && tree !== undefined,"Expected a closed source axiom path");
  while (pending.length) {
    const node = pending.pop();
    if (Array.isArray(node)) pending.push(node[1],node[0]);
    else { check(result.length < limit,"Source path exceeds the public chain"); result.push(node); }
  }
  return result;
}

export function compileChainCuts(model, bytes) {
  const cuts = chainCuts(model), chosen = sourceSlots(model,bytes,cuts.length);
  check(chosen.length === cuts.length,"Source path differs from the public chain");
  const library = new Library();
  for (const n of signature(model,cuts)) library.add(universe(n));
  for (const [j,{slots}] of cuts.entries()) {
    const at = slots.indexOf(chosen[j]), rank = Number(j !== 0);
    check(at >= 0,"Source chose an axiom outside the public cut");
    for (let i=0; i<slots.length; ++i) {
      const s = selector(rank,i ? 2 : 1);
      library.add(s.choose(Number(i !== 0 && at === i)),s.type);
    }
  }
  return library.encode();
}
