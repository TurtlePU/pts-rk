// The public reader supplies declaration-order words. The binary path keeps
// the identity of every URef, Ref and saved proof from the original MMB.
import {binaryDescriptor,pack,Scope} from "./scope.mjs";

function check(ok, message) { if (!ok) throw new Error(message); }

export class Expressions {
  nodes = new Map();
  constants = [];
  parameters = [];
  nextId = 0;
  intern(head, args = []) {
    if (!args.length) {
      const slots = head < 0 ? this.parameters : this.constants, i = head < 0 ? -1-head : head;
      return slots[i] ??= {head,args,id:this.nextId++};
    }
    const key = [head, ...args.map(a => a.id)].join(",");
    if (!this.nodes.has(key))
      this.nodes.set(key, {head, args, id: this.nextId++});
    return this.nodes.get(key);
  }
  lookup(head,args) {
    return args.length ? this.nodes.get([head,...args.map(a=>a.id)].join(",")) : this.constants[head];
  }
  parameter(i) { return this.intern(-1 - i); }
}

export function publicRows(bytes) {
  check(bytes.length % 4 === 0, "Invalid public signature words");
  let at = 0;
  function word() {
    check(at < bytes.length, "Truncated public signature");
    const result = bytes.readUInt32LE(at);
    at += 4;
    return result;
  }
  const wanted = word(), nsorts = word(), nops = word();
  const sorts = Array.from({length: nsorts}, word);
  const ops = Array.from({length: nops}, () => {
    const arity = word(), sort = word();
    return {sort, args: Array.from({length: arity}, word)};
  });
  const expr = new Expressions();
  function expression() {
    const id = word();
    if (id < 256) return expr.parameter(id);
    const head = id - 256;
    check(head < ops.length, "Unknown public operation");
    return expr.intern(head, ops[head].args.map(expression));
  }
  const rows = [];
  while (at < bytes.length) {
    const kind = word(), params = word(), hyps = word();
    rows.push({kind, params: Array.from({length: params}, word),
               hyps: Array.from({length: hyps}, expression), goal: expression()});
  }
  check(rows[wanted]?.kind === 6, "Missing public theorem");
  return {sorts, ops, expr, rows, wanted};
}

export function cursor(bytes, start, end) {
  return {
    at: start, end,
    next() {
      check(this.at < this.end, "Truncated MMB instruction");
      const b = bytes[this.at++], width = [0, 1, 2, 4][b >>> 6];
      check(width <= this.end - this.at, "Truncated MMB operand");
      const n = width ? bytes.readUIntLE(this.at, width) : 0;
      this.at += width;
      return [b & 63, n];
    }
  };
}

export function binaryRows(model, bytes, trackOrigins = false) {
  check(bytes.length >= 45 && bytes.readUInt32LE(0) === 0x42304d4d &&
        bytes[4] === 1 && bytes[5] === model.sorts.length &&
        bytes.readUInt32LE(8) === model.ops.length, "Wrong MMB signature");
  const count = bytes.readUInt32LE(12), table = bytes.readUInt32LE(20);
  const proofs = bytes.readUInt32LE(24), terms = bytes.readUInt32LE(16);
  check(terms >= 40+model.sorts.length && terms+8*model.ops.length <= table &&
        table+count*8 <= proofs && proofs < bytes.length, "Invalid MMB tables");
  function sortAt(at) {
    const sort = bytes[at+7];
    check(bytes.readUInt32LE(at) === 0 && bytes.readUInt32LE(at+3) === 0 &&
          sort < model.sorts.length, "A nonbinding parameter must have empty dependencies");
    return sort;
  }
  check(model.sorts.every((s,i) => bytes[40+i] === s),"Public and binary sorts differ");
  for (const [i,o] of model.ops.entries()) {
    const at = terms+8*i, desc = bytes.readUInt32LE(at+4);
    check(desc >= terms+8*model.ops.length && desc+8*(o.args.length+1) <= table &&
          bytes.readUInt16LE(at) === o.args.length && bytes[at+2] === o.sort &&
          (model.scoped ? [...o.formals,o.result].every((d,j)=>pack(binaryDescriptor(bytes,desc+8*j))===pack(d)) :
           o.args.every((s,j) => sortAt(desc+8*j) === s) && sortAt(desc+8*o.args.length) === o.sort),
          "Public and binary operations differ");
  }
  const stream = cursor(bytes, proofs, bytes.length);
  const rows = [];
  let publicIndex = 0, selected = -1, sorts = 0, ops = 0, visible = 0;
  for (let i = 0; i < model.sorts.length + model.ops.length + count; ++i) {
    const start = stream.at;
    const [kind, size] = stream.next();
    const end = start + size, begin = stream.at;
    check(end >= begin && end <= stream.end, "Invalid MMB declaration extent");
    stream.at = end;
    if (kind !== 14 && model.order)
      check(model.order[visible++] === kind, "Public and binary declaration order differs");
    if (kind === 4) { check(++sorts <= model.sorts.length, "Extra sort"); continue; }
    if (kind === 5) { check(++ops <= model.ops.length, "Extra term"); continue; }
    check(rows.length < count, "Extra MMB assertion");
    check([2,6,14].includes(kind), "Unsupported nonbinding declaration");
    const offset = table + 8 * rows.length;
    const n = bytes.readUInt32LE(offset), data = bytes.readUInt32LE(offset + 4);
    check(data >= table+count*8 && data + n*8 <= proofs, "MMB arguments outside declaration table");
    const formals = model.scoped ? Array.from({length:n},(_,j)=>binaryDescriptor(bytes,data+8*j)) : null;
    const binding = formals && new Scope(model,formals);
    const params = formals ? formals.map(d=>d.sort) : Array.from({length: n}, (_, j) => sortAt(data+j*8));
    check(params.every(s=>s<sorts),"Forward formal sort");
    const u = cursor(bytes, data + n*8, proofs);
    const saved = params.map((_, j) => model.expr.parameter(j));
    // A parameter descriptor or an actual UTerm/Term instruction pays for
    // each retained expression. A saved reference never creates an origin.
    const origins = trackOrigins ? new Map(saved.map((e,j)=>[e,data+8*j])) : undefined;
    let unifierWords = 0;
    function built(id,args,pos) {
      const e = model.expr.intern(id,args);
      binding?.application(e);
      if (origins && !origins.has(e)) origins.set(e,pos);
      return e;
    }
    function expression(want) {
      const parents = [];
      let e;
      for (;;) {
        const pos = u.at, [op,id] = u.next();
        ++unifierWords;
        if (op === 0x32) {
          e = saved[id];
          check(e, "Unfinished or unknown MMB unifier reference");
        } else {
          check((op === 0x30 || op === 0x31) && id < ops, "Unsupported unifier");
          const slot = op === 0x31 ? saved.push(null)-1 : -1;
          const signature = model.ops[id].args;
          if (signature.length) {
            parents.push({id,slot,signature,args:[],want,pos});
            want = signature[0];
            continue;
          }
          e = built(id,[],pos);
          if (slot >= 0) saved[slot] = e;
        }
        for (;;) {
          const sort = e.head < 0 ? params[-1-e.head] : model.ops[e.head].sort;
          check(want === undefined ? (model.sorts[sort] & 4) !== 0 : want === sort, "Ill-sorted MM0 unifier");
          if (!parents.length) return e;
          const parent = parents.at(-1), count = parent.args.push(e);
          if (count < parent.signature.length) { want = parent.signature[count]; break; }
          parents.pop();
          e = built(parent.id,parent.args,parent.pos);
          if (parent.slot >= 0) saved[parent.slot] = e;
          want = parent.want;
        }
      }
    }
    const goal = expression(), hyps = [];
    for (;;) {
      const [op, arg] = u.next();
      if (op === 0 && arg === 0) break;
      check(op === 0x36 && arg === 0, "Expected hypothesis delimiter");
      hyps.push(expression());
    }
    const row = {kind, params, formals, visibleSorts:sorts, hyps: hyps.reverse(), goal,
                 begin, end, visibleOps: ops, origins, unifierWords, unifierBytes: u.at - data, proofBytes: end-begin};
    if (kind !== 14) {
      const declared = model.rows[publicIndex];
      check(declared && declared.kind === kind && String(declared.params) === String(params) &&
            (!formals || formals.every((d,i)=>pack(declared.formals[i])===pack(d))) &&
            declared.goal === row.goal && declared.hyps.length === row.hyps.length &&
            declared.hyps.every((h,j) => h === row.hyps[j]), "Public and binary statements differ");
      row.public = publicIndex;
      if (publicIndex++ === model.wanted) selected = rows.length;
    }
    rows.push(row);
  }
  check(sorts === model.sorts.length && ops === model.ops.length && rows.length === count &&
        publicIndex === model.rows.length && selected >= 0 && stream.at + 5 === bytes.length &&
        bytes.subarray(stream.at).every(b => b === 0), "Incomplete nonbinding MMB");
  return {rows, selected};
}

export function replay(model, rows, index, bytes) {
  const row = rows[index], input = cursor(bytes, row.begin, row.end);
  const heap = row.params.map((_, i) => model.expr.parameter(i)), stack = [];
  const binding = model.scoped ? new Scope(model,row.formals) : null;
  const sortOf = e => binding ? binding.info.get(e).sort :
    e.head < 0 ? row.params[-1-e.head] : model.ops[e.head].sort;
  let hypotheses = 0, instructions = 0;
  function pop(proof) {
    const x = stack.pop();
    check(x && (x.proven !== undefined) === proof, "MMB stack kind mismatch");
    return x;
  }
  function take(n, proof) {
    const xs = [];
    for (let i=0; i<n; ++i) xs.push(pop(proof));
    return xs.reverse();
  }
  for (;;) {
    const pos = input.at, [op, id] = input.next();
    if (op === 0) { check(id === 0,"Invalid proof terminator"); break; }
    ++instructions;
    let result, save = false;
    switch (op) {
      case 0x10: case 0x11: {
        check(id < row.visibleOps, "Unknown term operator");
        const operator = model.ops[id], args = take(operator.args.length,false);
        check(args.every((e,j) => sortOf(e) === operator.args[j]),"Ill-sorted MM0 expression");
        result = model.expr.intern(id,args);
        binding?.application(result);
        if (row.origins && !row.origins.has(result)) row.origins.set(result,pos);
        save = op === 0x11; break;
      }
      case 0x12:
        check(id < heap.length, "Bad MMB reference");
        result = heap[id]; break;
      case 0x13: {
        check(binding && id<row.visibleSorts,"Unexpected MMB proof dummy");
        result=binding.dummy(id); save=true;
        if (row.origins) row.origins.set(result,pos);
        break;
      }
      case 0x14: case 0x15: {
        check(id < index, "Forward theorem reference");
        const proven = pop(false), callee = rows[id];
        const args = take(callee.params.length, false), premises = take(callee.hyps.length, true);
        check(args.every((e,j) => sortOf(e) === callee.params[j]),"Ill-sorted MM0 actual");
        binding?.theorem(callee.formals,args);
        const memo = new Map();
        function instantiate(root) {
          const todo = [[root,false]];
          while (todo.length) {
            const [e,ready] = todo.pop();
            if (memo.has(e)) continue;
            if (e.head < 0) memo.set(e,args[-1-e.head]);
            else if (!e.args.length) memo.set(e,e);
            else if (ready) {
              const actual = model.expr.lookup(e.head,e.args.map(x=>memo.get(x)));
              check(actual, "MM0 theorem instantiation differs from its unifier");
              memo.set(e,actual);
            } else {
              todo.push([e,true]);
              for (const x of e.args) if (!memo.has(x)) todo.push([x,false]);
            }
          }
          return memo.get(root);
        }
        check(instantiate(callee.goal) === proven &&
              premises.every((p,j) => instantiate(callee.hyps[j]) === p.proven),
              "MM0 theorem instantiation differs from its unifier");
        result = {proven, callee: id, args, premises};
        save = op === 0x15; break;
      }
      case 0x16: {
        const proven = pop(false);
        check(id === 0 && proven === row.hyps[hypotheses], "MMB hypothesis mismatch");
        heap.push({proven, hypothesis: hypotheses++});
        continue;
      }
      case 0x1f:
        check(id === 0 && stack.length, "Invalid MMB save");
        result = stack.pop(); save = true; break;
      default: throw new Error("Unsupported nonbinding proof instruction " + op);
    }
    stack.push(result);
    if (save) heap.push(result);
  }
  check(input.at === input.end && hypotheses === row.hyps.length && stack.length === 1 &&
        stack[0].proven === row.goal, "Bad final MM0 judgment");
  return {root: stack[0],instructions,dummies:binding?.dummies};
}
