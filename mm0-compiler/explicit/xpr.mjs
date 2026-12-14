// Named binders are internal. Only scoped de Bruijn indices reach the wire.
import {encodeNat, readNat} from "../nat.mjs";
import {certificateLimit, VerificationLimit} from "../verification.mjs";

export const header = Buffer.from("Explicit PTSrk Proof Certificate v7\n");
const sort = rank => ({tag: 0, rank});
const binder = (tag, id, domain, body) => ({tag, id, domain, body});
const application = (fn, arg) => ({tag: 2, fn, arg});

export function universe(rank) {
  const term = sort(rank);
  return {term, type: sort(0), proof: term};
}
export function variable(domain) {
  const term = {tag: 1, id: Symbol(), declared: domain.term};
  return {term, type: domain.term, domain, proof: term};
}
export function pi(v, body) {
  const term = binder(4, v.term.id, v.type, body.term);
  return {term, type: sort(Math.max(v.domain.type.rank + 1, body.type.rank)),
          proof: binder(4, v.term.id, v.domain.proof, body.proof)};
}
export function lam(v, body) {
  return {term: binder(3, v.term.id, v.type, body.term),
          type: binder(4, v.term.id, v.type, body.type),
          proof: {...binder(3, v.term.id, v.domain.proof, body.proof), annotation: body.type}};
}
export function close(vars, body, bind) {
  return vars.reduceRight((result, v) => bind(v, result), body);
}

function freeIn(id) {
  const memo = new WeakMap();
  return function free(t) {
    if (memo.has(t)) return memo.get(t);
    const result = t.tag === 1 ? t.id === id : t.tag === 2 ? free(t.fn) || free(t.arg)
      : (t.tag === 3 || t.tag === 4) && (free(t.domain) || (t.id !== id && free(t.body)));
    memo.set(t,result);
    return result;
  };
}

// Keep shared nodes shared. Refresh a binder only when an actual with a
// free occurrence of that name passes under it.
function substitute(body, id, arg) {
  const seen = new WeakMap(), occurs = freeIn(id), inArg = new Map();
  function visit(t) {
    if (!occurs(t)) return t;
    if (t.tag === 1) return arg;
    if (seen.has(t)) return seen.get(t);
    let result = t;
    if (t.tag === 2) {
      const f = visit(t.fn), x = visit(t.arg);
      if (f !== t.fn || x !== t.arg) result = application(f, x);
    } else {
      const domain = visit(t.domain);
      let name = t.id, body = t.body;
      if (name !== id && occurs(body)) {
        if (!inArg.has(name)) inArg.set(name,freeIn(name)(arg));
        if (inArg.get(name)) {
          name = Symbol();
          body = substitute(body,t.id,{tag:1,id:name,declared:domain});
        }
        body = visit(body);
      }
      result = binder(t.tag,name,domain,body);
    }
    seen.set(t, result);
    return result;
  }
  return visit(body);
}
export function apply(fn, ...args) {
  for (const arg of args) {
    const p = fn.type;
    if (p.tag !== 4) throw new Error("Expected a product at an MM0 application");
    const operand = atType(arg, p.domain);
    const proof = fn.term.tag === 5 ? {tag: 7, index: fn.term.index, arg: operand.proof}
      : {tag: 2, product: p, fn: fn.proof, arg: operand.proof};
    fn = {term: application(fn.term, arg.term), type: substitute(p.body, p.id, arg.term), proof};
  }
  return fn;
}
export function letIn(v, value, body) {
  return apply(lam(v, body), value);
}
export function arrow(domain, codomain) {
  return pi(variable(domain), codomain);
}

// Two scoped trees may have independently allocated binder names.
function same(a, b, left = new Map(), right = new Map()) {
  if (a === b && !left.size) return true;
  if (a.tag !== b.tag) return false;
  switch (a.tag) {
    case 0: return a.rank === b.rank;
    case 1: return left.has(a.id) ? left.get(a.id) === b.id : !right.has(b.id) && a.id === b.id;
    case 5: return a.index === b.index;
    case 2: return same(a.fn,b.fn,left,right) && same(a.arg,b.arg,left,right);
    default: {
      if (!same(a.domain,b.domain,left,right)) return false;
      const l = left.get(a.id), r = right.get(b.id);
      left.set(a.id,b.id); right.set(b.id,a.id);
      const ok = same(a.body,b.body,left,right);
      if (l === undefined) left.delete(a.id); else left.set(a.id,l);
      if (r === undefined) right.delete(b.id); else right.set(b.id,r);
      return ok;
    }
  }
}

const volumes = new WeakMap();
function volume(t) {
  if (volumes.has(t)) return volumes.get(t);
  const children = t.tag === 2 ? volume(t.fn)+volume(t.arg)
    : (t.tag === 3 || t.tag === 4) ? volume(t.domain)+volume(t.body) : 0;
  if (children >= certificateLimit) throw new VerificationLimit("Explicit conversion term exceeds the output budget");
  volumes.set(t,children+1);
  return children+1;
}

// Only the local lets introduced to share expression nodes can reduce in
// nonbinding types. Marks use preorder positions in the preceding literal.
function contract(t) {
  if (t.tag === 2 && t.fn.tag === 3)
    return {mark:0, result:substitute(t.fn.body,t.fn.id,t.arg)};
  if (t.tag < 2 || t.tag > 4) return null;
  const first = t.tag === 2 ? t.fn : t.domain, second = t.tag === 2 ? t.arg : t.body;
  const rebuild = (a,b) => t.tag === 2 ? application(a,b) : binder(t.tag,t.id,a,b);
  const l = contract(first);
  if (l) return {mark:1+l.mark, result:rebuild(l.result,second)};
  const r = contract(second);
  return r && {mark:1+volume(first)+r.mark, result:rebuild(first,r.result)};
}

function decorate(t, scope = new Map()) {
  switch (t.tag) {
    case 0: return universe(t.rank);
    case 1: return scope.get(t.id) ?? {term:t, type:t.declared, proof:t};
    case 5: return {term:t, type:t.declared, proof:t};
    case 2: return apply(decorate(t.fn,scope),decorate(t.arg,scope));
    default: {
      const domain = decorate(t.domain,scope), v = variable(domain);
      const locals = new Map(scope);
      locals.set(t.id,v);
      const body = decorate(t.body,locals);
      return t.tag === 4 ? pi(v,body) : lam(v,body);
    }
  }
}

function atType(value,target) {
  if (value.type === target || same(value.type,target)) return value;
  const paths = [value.type,target].map(start => ({start, steps:[]}));
  const ends = [value.type,target];
  ends.forEach(volume);
  let budget = certificateLimit;
  while (!same(ends[0],ends[1])) {
    const steps = ends.map(contract);
    // Close a one-sided conversion before opening lets in its common operand.
    const meeting = steps.findIndex((s,i) => s && same(s.result,ends[1-i]));
    if (!steps.some(Boolean)) throw new Error("MM0 application has incompatible explicit types");
    for (const [i,step] of steps.entries()) {
      if (!step || (meeting >= 0 && i !== meeting)) continue;
      budget -= 1+volume(step.result);
      if (budget < 0) throw new VerificationLimit("Explicit conversion path exceeds the output budget");
      paths[i].steps.push(step); ends[i] = step.result;
    }
  }
  return {term:value.term,type:target,proof:{tag:6,source:paths[0],target:paths[1],
          targetType:decorate(target).proof,subject:value.proof}};
}

class Writer {
  bytes = [];
  scope = new Map();
  depth = 0;
  put(...part) {
    if (this.bytes.length + part.length > certificateLimit)
      throw new VerificationLimit("Explicit certificate exceeds the output byte budget");
    this.bytes.push(...part);
  }
  under(id, run) {
    const prior = this.scope.get(id);
    this.scope.set(id, this.depth++);
    run();
    --this.depth;
    if (prior === undefined) this.scope.delete(id);
    else this.scope.set(id, prior);
  }
  leaf(t) {
    let n = t.rank ?? t.index;
    if (t.tag === 1) {
      if (!this.scope.has(t.id)) throw new Error("Escaping binder in explicit output");
      n = this.depth - 1 - this.scope.get(t.id);
    }
    this.put(t.tag, ...encodeNat(n));
  }
  raw(t) {
    if (t.tag === 2) {
      this.put(2); this.raw(t.fn); this.raw(t.arg);
    } else if (t.tag === 3 || t.tag === 4) {
      this.put(t.tag); this.raw(t.domain); this.under(t.id, () => this.raw(t.body));
    } else this.leaf(t);
  }
  proof(p) {
    switch (p.tag) {
      case 2:
        this.proof(p.fn); this.proof(p.arg); this.put(2);
        this.raw(p.product.domain); this.under(p.product.id, () => this.raw(p.product.body));
        break;
      case 3: case 4:
        this.proof(p.domain);
        this.under(p.id, () => {
          this.proof(p.body); this.put(p.tag);
          if (p.tag === 3) this.raw(p.annotation);
        });
        break;
      case 6:
        this.proof(p.subject); this.proof(p.targetType); this.put(6);
        for (const path of [p.source,p.target]) {
          this.raw(path.start);
          for (const {mark,result} of path.steps) {
            this.put(1,...encodeNat(mark)); this.raw(result);
          }
          this.put(0);
        }
        break;
      case 7:
        this.proof(p.arg); this.put(7, ...encodeNat(p.index));
        break;
      default: this.leaf(p);
    }
  }
}

export function rawBytes(term) {
  const w = new Writer();
  w.raw(term);
  return Buffer.from(w.bytes);
}

export function globalRef(index, statement) {
  const term = {tag: 5, index, declared: statement};
  return {term, type: statement, proof: term};
}

export class Library {
  entries = [];
  add(value, statement = value.type) {
    const ref = globalRef(this.entries.length,statement);
    this.entries.push({value: atType(value,statement), statement});
    return ref;
  }
  encode() {
    const w = new Writer();
    w.put(...header, ...encodeNat(this.entries.length));
    for (const {value, statement} of this.entries) {
      w.proof(value.proof); w.put(8); w.raw(statement);
    }
    return Buffer.from(w.bytes);
  }
}

export function headerLength(bytes) {
  const i = header.length - 1;
  if (!bytes.subarray(0,i).equals(header.subarray(0,i))) return 0;
  return bytes[i] === 10 ? i + 1 : bytes[i] === 13 && bytes[i+1] === 10 ? i + 2 : 0;
}

// Locate each complete literal classifier independently of the writer. The
// stock checker validates typing, marks, reference scope and the proof stack.
export function layout(bytes) {
  let at = headerLength(bytes);
  if (!at) throw new Error("Expected XPR7");
  function byte() {
    if (at >= bytes.length) throw new Error("Truncated XPR7 certificate");
    return bytes[at++];
  }
  function nat() {
    const [n, end] = readNat(bytes, at);
    at = end;
    return n;
  }
  function raw() {
    let slots = 1;
    while (slots) {
      const tag = byte();
      if (tag >= 2 && tag <= 4) ++slots;
      else if (tag <= 1 || tag === 5) { nat(); --slots; }
      else throw new Error("Invalid XPR7 term tag");
    }
  }
  function path() {
    raw();
    while (byte()) { nat(); raw(); }
  }
  const count = nat();
  if (count < 1n || count > BigInt(bytes.length - at)) throw new Error("Invalid XPR7 entry count");
  const entries = [];
  for (let i = 0; i < Number(count); ++i) {
    const start = at;
    let annotations = 0, paths = 0, casts = 0, uses = 0;
    for (let tag = byte(); tag !== 8; tag = byte()) {
      const fields = at;
      if (tag <= 1 || tag === 5 || tag === 7) { nat(); if (tag === 7) ++uses; }
      else if (tag === 2 || tag === 3) {
        raw(); if (tag === 2) raw(); annotations += at-fields;
      } else if (tag === 6) { path(); path(); paths += at-fields; ++casts; }
      else if (tag !== 4) throw new Error("Invalid XPR7 proof tag");
    }
    const classifier = at;
    raw();
    entries.push({start, classifier, end: at, annotations, paths, casts, uses});
  }
  if (at !== bytes.length) throw new Error("Trailing XPR7 data");
  return entries;
}
