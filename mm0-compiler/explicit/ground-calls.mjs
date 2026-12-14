// Nominal types for ground atoms and curried suffixes. Each wire fragment
// below is ordinary XPR7. Only the public declarations and goal are pinned.
import {encodeNat,readNat} from "../nat.mjs";
import {certificateLimit,VerificationLimit} from "../verification.mjs";
import {binaryRows,replay} from "./nonbinding.mjs";
import {header,layout} from "./xpr.mjs";

const cat = (...parts) => Buffer.concat(parts);
const op = Buffer.of;
const field = (tag,n) => cat(op(tag),encodeNat(n));
const sort = n => field(0,n);
const ref = n => field(5,n);
const use = n => field(7,n);
const local = n => field(1,n);
const pi = (a,b) => cat(op(4),a,b);
const product = (a,b) => cat(a,b,op(4));
const lambda = (d,body,type) => cat(d,body,op(3),type);
const end = type => cat(op(8),type);
const u0 = sort(0), voidType = pi(u0,local(0));
function need(ok,msg) { if (!ok) throw new Error(msg); }

// Forward Horn closure in the context of the selected hypotheses. Keep the
// first firing for each atom, with its operands in declaration order. Repeated
// antecedents contribute repeated notifications to the same rule.
export function groundClosure(model) {
  const target=model.rows[model.wanted], pending=[], waiting=model.ops.map(()=>[]);
  const reasons=new Map(), agenda=[];
  function reach(a,reason) {
    if (!reasons.has(a)) { reasons.set(a,reason); agenda.push(a); }
  }
  target.hyps.forEach((h,i)=>reach(h.head,{hyp:i}));
  for (let i=0; i<model.wanted; ++i) {
    const row=model.rows[i];
    if (row.kind!==2) continue;
    pending[i]=row.hyps.length;
    if (!pending[i]) reach(row.goal.head,{law:i});
    for (const h of row.hyps) waiting[h.head].push(i);
  }
  for (let j=0; j<agenda.length; ++j)
    for (const i of waiting[agenda[j]])
      if (--pending[i]===0) reach(model.rows[i].goal.head,{law:i});
  return reasons;
}

// A second pass checks the proposed explanations. Even an arbitrary agenda
// cannot make an unsupported atom available. Checking closure also detects
// a missing firing without imposing an order on independent rules.
export function checkGroundPlan(model,reasons) {
  const target=model.rows[model.wanted], seen=new Set();
  for (const [a,r] of reasons) {
    if (r.hyp!==undefined) need(target.hyps[r.hyp]?.head===a,"Invalid ground hypothesis");
    else {
      const row=model.rows[r.law];
      need(r.law<model.wanted && row?.kind===2 && row.goal.head===a &&
           row.hyps.every(h=>seen.has(h.head)),"Unjustified ground firing");
    }
    seen.add(a);
  }
  need(target.hyps.every(h=>seen.has(h.head)),"Missing ground hypothesis");
  for (let i=0;i<model.wanted;++i) {
    const row=model.rows[i];
    if (row.kind===2 && row.hyps.every(h=>seen.has(h.head)))
      need(seen.has(row.goal.head),"Incomplete ground closure");
  }
}

class Entries {
  bodies = [];
  length = header.length;
  add(body,type) {
    const bytes=cat(body,end(type)), i=this.bodies.length;
    this.length+=bytes.length;
    if (this.length>certificateLimit) throw new VerificationLimit("Ground certificate exceeds the output budget");
    this.bodies.push(bytes);
    return i;
  }
  encode() {
    const count=encodeNat(this.bodies.length);
    if (this.length+count.length>certificateLimit) throw new VerificationLimit("Ground certificate exceeds the output budget");
    return Buffer.concat([header,count,...this.bodies]);
  }
}

// For a sealed carrier K, values have type K → K. The public declarations
// of pack and open can later be interpreted at any model of the MM0 axioms.
function valueType(id,rank) {
  const k=ref(id);
  return {id,rank,raw:pi(k,k),form:product(k,k),identity:lambda(k,local(0),k)};
}
function arrowEntries(id,domain,tail) {
  const raw=pi(domain.raw,tail.raw), form=product(domain.form,tail.form);
  const rank=Math.max(domain.rank+2,tail.rank+1);
  const t=valueType(id,rank);
  t.domain=domain; t.tail=tail;
  t.pack=id+1; t.open=id+2;
  return {type:t,entries:[[form,sort(rank)],
    [lambda(form,t.identity,t.raw),pi(raw,t.raw)],
    [lambda(t.form,lambda(domain.form,tail.identity,tail.raw),raw),pi(t.raw,raw)]]};
}
function arrowType(lib,domain,tail) {
  const descriptor=arrowEntries(lib.bodies.length,domain,tail);
  for (const [body,type] of descriptor.entries) lib.add(body,type);
  return descriptor.type;
}

function publicTheory(model) {
  need(model.sorts.length===1 && model.sorts[0]===6 && model.ops.every(o=>!o.args.length) &&
       model.rows.slice(0,model.wanted+1).every(r=>!r.params.length),"Expected ground MM0 with nullary atoms");
  const lib=new Entries(), laws=new Map(), target=model.rows[model.wanted];
  const mark=n=>lib.add(sort(n),u0);
  // Ordinals also bind duplicate declarations and the order of nominal atoms.
  mark(model.wanted); mark(model.ops.length);
  for (let i=0; i<=model.wanted; ++i) {
    const r=model.rows[i];
    if (r.kind!==2 && i!==model.wanted) continue;
    mark(i); mark(r.hyps.length);
    for (const h of r.hyps) mark(h.head);
    mark(r.goal.head);
  }
  const atoms=model.ops.map(()=>valueType(lib.add(u0,u0),0));
  const tails=atoms.map(()=>new Map()), suffixes=[];
  function type(row) {
    let t=atoms[row.goal.head];
    for (let j=row.hyps.length-1;j>=0;--j) {
      const a=row.hyps[j].head, byTail=tails[a];
      let arrow=byTail.get(t.id);
      if (!arrow) {
        arrow=arrowType(lib,atoms[a],t);
        byTail.set(t.id,arrow); suffixes.push(arrow);
      }
      t=arrow;
    }
    return t;
  }
  for (let i=0; i<model.wanted; ++i) {
    const row=model.rows[i];
    if (row.kind!==2) continue;
    const t=type(row); laws.set(i,{index:lib.add(t.identity,t.raw),type:t});
  }
  const hypotheses=target.hyps.map(h=>{
    const t=atoms[h.head]; return lib.add(t.identity,t.raw);
  });
  const reasons=groundClosure(model);
  checkGroundPlan(model,reasons);
  const goal=reasons.has(target.goal.head) ? atoms[target.goal.head].raw : voidType;
  return {lib,atoms,laws,hypotheses,type,goal,reasons,suffixes};
}

export function pinGroundCalls(model,bytes,entries=layout(bytes)) {
  const theory=publicTheory(model), {lib,goal}=theory, last=entries.at(-1);
  need(entries.length>lib.bodies.length,"Missing ground theorem");
  for (const [i,expected] of lib.bodies.entries())
    need(bytes.subarray(entries[i].start,entries[i].end).equals(expected),"Different public ground declarations");
  need(bytes.subarray(last.classifier,last.end).equals(goal),"Different ground theorem classifier");
  return theory;
}

// A private suffix is an ordinary triple with the same definition as a public
// suffix. Recover its two earlier carriers from the formation proof. Other
// checked private entries keep their ordinary meanings when opening a model.
export function privateArrows(theory,bytes,entries) {
  const types=new Map([...theory.atoms,...theory.suffixes].map(t=>[t.id,t]));
  const found=[];
  for (let i=theory.lib.bodies.length;i+2<entries.length;++i) {
    const {start,classifier}=entries[i];
    if (bytes[start]!==5) continue;
    const [domain]=readNat(bytes,start+1), a=types.get(Number(domain));
    if (!a || start+a.form.length>=classifier || !bytes.subarray(start,start+a.form.length).equals(a.form)
        || bytes[start+a.form.length]!==5) continue;
    const [tail]=readNat(bytes,start+a.form.length+1), b=types.get(Number(tail));
    if (!b) continue;
    const desc=arrowEntries(i,a,b);
    if (!desc.entries.every(([body,type],j)=>bytes.subarray(entries[i+j].start,entries[i+j].end)
        .equals(cat(body,end(type))))) continue;
    found.push(desc.type); types.set(i,desc.type); i+=2;
  }
  return found;
}

// A postorder traversal of node identities gives one local let for each
// multiply referenced call. Its domain and body classifier are nominal.
function retained(root,onCall) {
  const uses=new Map(), order=[], todo=[[root,false]];
  while (todo.length) {
    const [p,done]=todo.pop();
    if (done) { order.push(p); continue; }
    const n=uses.get(p) || 0; uses.set(p,n+1);
    if (n || p.hypothesis!==undefined) continue;
    onCall(p.callee);
    todo.push([p,true]);
    for (let i=p.premises.length-1; i>=0; --i) todo.push([p.premises[i],false]);
  }
  return {root,order,shared:order.filter(p=>uses.get(p)>1)};
}

// The named theorem's hypotheses are already global. Give each closed call
// one entry, cutting very wide applications every 64 operands. This bounds
// the stock checker's recursive descent even for a stack of nested wide calls.
function closedProof(theory,graph,refs,goal) {
  const values=new Map(), {lib,hypotheses}=theory;
  const index=p=>p.hypothesis===undefined ? values.get(p) : hypotheses[p.hypothesis];
  for (const p of graph.order) {
    const callee=refs.get(p.callee);
    let id=callee.index, t=callee.type;
    for (let j=0;j<p.premises.length;) {
      const code=[ref(id)], end=Math.min(j+64,p.premises.length);
      for (;j<end;++j) {
        code.push(use(t.open),ref(index(p.premises[j])),op(2),t.domain.raw,t.tail.raw);
        t=t.tail;
      }
      id=lib.add(Buffer.concat(code),t.raw);
    }
    values.set(p,id);
  }
  if (!graph.root.premises?.length) lib.add(ref(index(graph.root)),goal.raw);
}

export function compileGroundCalls(model,bytes) {
  const theory=publicTheory(model), {lib,atoms,laws,type}=theory;
  const {rows,selected}=binaryRows(model,bytes), live=new Set([selected]), graphs=new Map(), refs=new Map();
  for (let i=selected; i>=0; --i) {
    if (!live.has(i) || rows[i].kind===2) continue;
    need(!rows[i].params.length,"Expected ground private lemma");
    graphs.set(i,retained(replay(model,rows,i,bytes).root,j=>live.add(j)));
  }
  // Instantiate each retained source signature once. The result also records
  // all additional private arrow declarations before any proof body.
  const shapes=new Map();
  for (let i=0; i<=selected; ++i) if (live.has(i)) {
    if (rows[i].kind===2) refs.set(i,laws.get(rows[i].public));
    else if (i!==selected) shapes.set(i,type(rows[i]));
  }
  for (let i=0; i<=selected; ++i) {
    const graph=graphs.get(i);
    if (!graph) continue;
    const row=rows[i], goal=atoms[row.goal.head], args=row.hyps;
    if (i===selected) {
      need(theory.reasons.has(row.goal.head),"No ground derivation of the public goal");
      closedProof(theory,graph,refs,goal); break;
    }
    const binders=[], shared=new Map(), chunks=[];
    let length=0;
    function put(b) {
      length+=b.length;
      if (lib.length+length>certificateLimit) throw new VerificationLimit("Ground proof exceeds the output budget");
      chunks.push(b);
    }
    function expression(node,depth) {
      const todo=[node];
      while (todo.length) {
        const p=todo.pop();
        if (Buffer.isBuffer(p)) { put(p); continue; }
        if (shared.has(p)) { put(local(depth-1-shared.get(p))); continue; }
        if (p.hypothesis!==undefined) {
          put(local(depth-1-p.hypothesis)); continue;
        }
        const callee=refs.get(p.callee);
        put(ref(callee.index));
        let t=callee.type;
        const ops=[];
        for (const arg of p.premises) {
          ops.push(use(t.open),arg,cat(op(2),t.domain.raw,t.tail.raw)); t=t.tail;
        }
        for (let k=ops.length-1;k>=0;--k) todo.push(ops[k]);
      }
    }
    let t=shapes.get(i);
    for (const h of args) { put(atoms[h.head].form); binders.push(t); t=t.tail; }
    // A let is (λv.body) actual. Emit its lambda domains forwards and its
    // actuals backwards. An actual may refer only to preceding let binders.
    for (const p of graph.shared) {
      shared.set(p,args.length+shared.size); put(atoms[p.proven.head].form);
    }
    expression(graph.root,args.length+shared.size);
    for (let k=graph.shared.length-1;k>=0;--k) {
      const p=graph.shared[k]; shared.delete(p);
      put(cat(op(3),goal.raw)); expression(p,args.length+k);
      put(cat(op(2),atoms[p.proven.head].raw,goal.raw));
    }
    for (const b of binders.reverse()) put(cat(op(3),b.tail.raw,use(b.pack)));
    const out=shapes.get(i);
    refs.set(i,{index:lib.add(Buffer.concat(chunks,length),out.raw),type:out});
  }
  return lib.encode();
}
