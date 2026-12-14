import {universe, variable, close, pi, lam, apply, arrow, letIn, Library, rawBytes} from "./xpr.mjs";
import {binaryRows, replay} from "./nonbinding.mjs";
import {chainClassifier, compileChain} from "./chain.mjs";

function arrows(n, domain, result) {
  while (n-- > 0) result = arrow(domain, result);
  return result;
}

// W(n,A,R) turns r:R into a function discarding n arguments of type A.
// W(l+r) applies W(l) at the result type of W(r). Both half-blocks are
// earlier closed entries, even when crossing from rank b to max(a+1,b).
function weakeningBlocks(library) {
  const cache = new Map();
  return function block(n, a, b) {
    const key = [n,a,b].join("/");
    if (cache.has(key)) return cache.get(key);
    const A = variable(universe(a)), R = variable(universe(b)), x = variable(R);
    let result;
    if (n === 1) result = lam(variable(A), x);
    else {
      const left = Math.floor(n / 2), right = n - left;
      const tail = arrows(right, A, R);
      const inner = apply(block(right,a,b), A, R, x);
      result = apply(block(left,a,tail.type.rank), A, tail, inner);
    }
    const helper = library.add(close([A,R,x], result, lam));
    cache.set(key, helper);
    return helper;
  };
}

function projection(row, chosen) {
  const library = new Library();
  const block = weakeningBlocks(library);
  const params = row.params.map(() => variable(universe(0)));
  const domains = row.hyps.map(h => params[-1-h.head]);
  const goal = params[-1-row.goal.head];
  const statement = close(params, domains.reduceRight((t,a) => arrow(a,t), goal), pi);
  if (chosen === undefined) return statement;
  if (!goal || domains[chosen] !== goal) throw new Error("Wrong projection hypothesis");
  const witness = variable(goal);
  let body = witness, type = goal;
  for (let end = domains.length; end;) {
    if (end-1 === chosen) {
      body = lam(witness,body); type = arrow(goal,type); --end;
      continue;
    }
    const A = domains[end-1];
    let begin = end-1;
    while (begin && begin-1 !== chosen && domains[begin-1] === A) --begin;
    const n = end-begin;
    if (n < 8) {
      for (let j = 0; j<n; ++j) body = lam(variable(A),body);
    } else body = apply(block(n,A.type.rank,type.type.rank), A, type, body);
    type = arrows(n,A,type);
    end = begin;
  }
  library.add(close(params, body, lam), statement.term);
  return library;
}

// A public axiom can supply the selected conclusion only if its pattern
// matches, treating the selected theorem's parameters as rigid variables.
function matches(pattern, value) {
  const mapped = new Map(), pending = [[pattern,value]];
  while (pending.length) {
    const [p,v] = pending.pop();
    if (mapped.has(p)) { if (mapped.get(p) !== v) return false; continue; }
    mapped.set(p,v);
    if (p.head < 0) continue;
    if (p.head !== v.head) return false;
    p.args.forEach((child,i) => pending.push([child,v.args[i]]));
  }
  return true;
}

function forcedProjection(model) {
  const row = model.rows[model.wanted];
  return row.hyps.includes(row.goal) &&
    !model.rows.slice(0,model.wanted).some(r => r.kind === 2 && matches(r.goal,row.goal));
}

function view(model, projectionOnly) {
  const vars = [];
  function bind(domain) { const v = variable(domain); vars.push(v); return v; }
  // The public hypotheses and conclusion fix the observable operators. Other
  // operators of one signature may share a representative, even at empty sorts.
  const mentioned = new Set(), visited = new Set();
  function observe(e) {
    if (e.head < 0 || visited.has(e)) return;
    visited.add(e); mentioned.add(e.head); e.args.forEach(observe);
  }
  const selected = model.rows[model.wanted], sorts = new Set(selected.params);
  const proofSorts = new Set();
  for (const [i,row] of model.rows.entries()) {
    if (i !== model.wanted && (projectionOnly || row.kind !== 2 || i > model.wanted)) continue;
    row.hyps.forEach(observe); observe(row.goal);
    for (const e of [...row.hyps,row.goal])
      proofSorts.add(e.head < 0 ? row.params[-1-e.head] : model.ops[e.head].sort);
  }
  for (const i of mentioned) {
    sorts.add(model.ops[i].sort); model.ops[i].args.forEach(s => sorts.add(s));
  }
  const carriers = [], families = [];
  for (const [i,flag] of model.sorts.entries()) {
    carriers.push(!projectionOnly || sorts.has(i) ? bind(universe(0)) : null);
    families.push(flag === 6 && (!projectionOnly || proofSorts.has(i))
      ? bind(arrow(carriers[i],universe(i))) : null);
  }
  const representative = new Map();
  const signatures = model.ops.map(o => [o.sort,...o.args].join(","));
  for (const i of mentioned) representative.set(signatures[i],i);
  for (const [i,key] of signatures.entries())
    if (!representative.has(key)) representative.set(key,i);
  const ops = model.ops.map((o,i) => (mentioned.has(i) || (!projectionOnly && representative.get(signatures[i]) === i))
    ? bind(o.args.reduceRight((t,s) => arrow(carriers[s],t), carriers[o.sort])) : null);
  if (!projectionOnly)
    for (const [i,key] of signatures.entries()) ops[i] ??= ops[representative.get(key)];
  function clause(row) {
    const params = row.params.map(s => variable(carriers[s]));
    const memo = new Map();
    function formula(root) {
      if (root.head < 0) return params[-1-root.head];
      if (memo.has(root)) return memo.get(root);
      // A shared non-leaf becomes a local let in a carrier-valued expression.
      // Its body type is the carrier, irrespective of how often the term is used.
      const counts = new Map(), parent = new Map(), order = [];
      function visit(e, owner) {
        const n = counts.get(e) || 0;
        counts.set(e,n+1);
        if (!n) parent.set(e,owner);
        else if (parent.get(e) !== owner) parent.set(e,null);
        if (n || e.head < 0) return;
        e.args.forEach(a => visit(a,e)); order.push(e);
      }
      visit(root);
      const values = new Map(), lets = [];
      const value = e => e.head < 0 ? params[-1-e.head] : values.get(e);
      for (const e of order) {
        const local = new Map();
        for (const a of e.args)
          if (a.head >= 0 && counts.get(a) > 1 && parent.get(a) === e && !local.has(a))
            local.set(a,variable(carriers[model.ops[a.head].sort]));
        let v = apply(ops[e.head], ...e.args.map(a => local.get(a) ?? value(a)));
        for (const [a,x] of [...local].reverse()) v = letIn(x,value(a),v);
        if (counts.get(e) > 1 && !parent.get(e)) {
          const x = variable(carriers[model.ops[e.head].sort]);
          lets.push([x,v]); v = x;
        }
        values.set(e,v);
      }
      const result = lets.reduceRight((t,[x,v]) => letIn(x,v,t), value(root));
      memo.set(root,result);
      return result;
    }
    function holds(e) {
      const sort = e.head < 0 ? row.params[-1-e.head] : model.ops[e.head].sort;
      if (!families[sort]) throw new Error("Expected a provable sort");
      return apply(families[sort], formula(e));
    }
    const hyps = row.hyps.map(e => variable(holds(e)));
    const locals = [...params,...hyps];
    return {formula, holds, hyps, locals, type:close(locals, holds(row.goal), pi)};
  }
  const distinct = new Map();
  const axioms = model.rows.map((row,i) => {
    if (projectionOnly || i > model.wanted || row.kind !== 2) return null;
    const key = [row.params.join(","), row.hyps.map(h => h.id).join(","), row.goal.id].join("/");
    if (!distinct.has(key)) distinct.set(key,bind(clause(row).type));
    return distinct.get(key);
  });
  return {vars, clause, axioms};
}

export function expectedClassifier(model, profile) {
  if (profile === "abstract-chain") return chainClassifier(model);
  const row = model.rows[model.wanted];
  if (profile === "projection") {
    if (model.ops.length || model.sorts.length !== 1 || model.sorts[0] !== 6 ||
        model.rows.some(r => r.kind !== 6))
      throw new Error("Expected an MM0 projection signature");
    return rawBytes(projection(row).term);
  }
  const env = view(model,forcedProjection(model));
  return rawBytes(close(env.vars, env.clause(row).type, pi).term);
}

export function compileExplicit(model, bytes, profile) {
  if (profile === "abstract-chain") return compileChain(model,bytes);
  const {rows,selected} = binaryRows(model,bytes);
  if (profile === "projection") {
    const {root} = replay(model,rows,selected,bytes);
    if (root.hypothesis === undefined) throw new Error("Expected a hypothesis projection");
    return projection(rows[selected], root.hypothesis).encode();
  }
  const library = new Library(), globals = new Map(), graphs = new Map();
  const live = new Set([selected]);
  for (let i=selected; i>=0; --i) {
    if (!live.has(i) || rows[i].kind === 2) continue;
    const graph = replay(model,rows,i,bytes);
    graphs.set(i,graph);
    const counts = new Map();
    function visit(p) {
      const n = counts.get(p) || 0;
      counts.set(p,n+1);
      if (n || p.hypothesis !== undefined) return;
      live.add(p.callee); p.premises.forEach(visit);
    }
    visit(graph.root);
    graph.counts = counts;
  }
  const order = [...graphs.keys()].reverse();
  if (forcedProjection(model)) {
    // Trace the chosen hypothesis through private calls. An axiom-origin
    // proof would instantiate an earlier public axiom at the conclusion.
    const origins = new Map();
    for (const i of order) {
      let p = graphs.get(i).root;
      while (p && p.hypothesis === undefined) p = p.premises[origins.get(p.callee)];
      origins.set(i,p?.hypothesis);
    }
    const env = view(model,true), scope = env.clause(rows[selected]);
    const h = origins.get(selected);
    if (h === undefined || rows[selected].hyps[h] !== rows[selected].goal)
      throw new Error("Missing source hypothesis at the publicly determined projection");
    library.add(close([...env.vars,...scope.locals],scope.hyps[h],lam),close(env.vars,scope.type,pi).term);
    return library.encode();
  }
  for (const i of order) {
    const env = view(model,false);
    const scope = env.clause(rows[i]), graph = graphs.get(i);
    const bindings = [], values = new Map();
    function proof(p) {
      if (p.hypothesis !== undefined) return scope.hyps[p.hypothesis];
      if (values.has(p)) return values.get(p);
      const callee = rows[p.callee];
      const rule = callee.kind === 2 ? env.axioms[callee.public] : apply(globals.get(p.callee), ...env.vars);
      let value = apply(rule, ...p.args.map(scope.formula), ...p.premises.map(proof));
      if (graph.counts.get(p) > 1) {
        const x = variable(scope.holds(p.proven));
        bindings.push([x,value]); value = x;
      }
      values.set(p,value);
      return value;
    }
    const body = proof(graph.root);
    const result = bindings.reduceRight((t,[x,v]) => letIn(x,v,t),body);
    const value = close(env.vars, close(scope.locals,result,lam), lam);
    globals.set(i,library.add(value,close(env.vars,scope.type,pi).term));
  }
  return library.encode();
}
