// Each scoped expression gets an opaque global K : U1. An operand must cross
// a stock-checked arrow K_offered → K_required. Only its classifier is pinned.
import {encodeNat,readNat} from "../nat.mjs";
import {certificateLimit,VerificationLimit} from "../verification.mjs";
import {pack,unpack,Scope} from "./scope.mjs";
import {binaryRows,replay} from "./nonbinding.mjs";
import {header,layout} from "./xpr.mjs";

function need(ok,msg) { if (!ok) throw new Error(msg); }
const field = n => Buffer.concat([Buffer.of(0),encodeNat(n),Buffer.of(8,0,0)]);
const tag = Buffer.of(0,0,0,0,4,8,0,1);
const ref = n => Buffer.concat([Buffer.of(5),encodeNat(n)]);
const arrow = (a,b) => Buffer.concat([Buffer.of(4),ref(a),ref(b)]);
const identity = (a,b) => Buffer.concat([ref(a),Buffer.of(1,0,3),ref(a),Buffer.of(8),arrow(a,b)]);
export {field,tag,ref,arrow,identity};
const signature = function*(model) {
  yield model.scoped ? 74 : 73; yield model.wanted; yield model.sorts.length; yield* model.sorts;
  yield model.ops.length;
  for (const op of model.ops) {
    yield model.scoped ? pack(op.result) : op.sort; yield op.args.length;
    if (model.scoped) for (const d of op.formals) yield pack(d);
    else yield* op.args;
  }
};

// Postorder without recursion or unfolding a saved subtree.
function collect(roots,children) {
  const ids=new Map(), nodes=[], todo=roots.map(n=>[n,false]).reverse();
  while (todo.length) {
    const [n,ready]=todo.pop();
    if (ids.has(n)) continue;
    if (ready) { ids.set(n,nodes.length); nodes.push(n); continue; }
    todo.push([n,true]);
    const args=children(n);
    for (let i=args.length-1;i>=0;--i) if (!ids.has(args[i])) todo.push([args[i],false]);
  }
  return {nodes,ids};
}

export function compileSymbolic(model,bytes,audit) {
  const {rows,selected}=binaryRows(model,bytes,true);
  const out=[]; let size=header.length, proofBytes=0, proofWords=0, inProof=false;
  let declarationWords=model.sorts.length+model.ops.reduce((n,o)=>n+1+o.args.length,0);
  function put(b) {
    if ((size+=b.length)>certificateLimit) throw new VerificationLimit("Symbolic certificate exceeds output budget");
    if (inProof) proofBytes+=b.length;
    out.push(b);
    return out.length-1;
  }
  const mark=n=>put(field(n));
  for (const n of signature(model)) mark(n);
  for (let i=0;i<=selected;++i) {
    const r=rows[i], graph=r.kind===2 ? null : replay(model,rows,i,bytes);
    proofWords+=graph?.instructions ?? 0;
    declarationWords+=1+r.params.length+r.hyps.length+r.unifierWords;
    const proofs=collect(graph?[graph.root]:[],p=>p.premises ?? []);
    const roots=[...r.hyps,r.goal];
    for (const p of proofs.nodes) { roots.push(p.proven); for (const arg of p.args ?? []) roots.push(arg); }
    const {nodes,ids}=collect(roots,e=>e.args), tags=[];
    mark(r.kind); mark(r.params.length);
    if (model.scoped) r.formals.forEach(d=>mark(pack(d))); else r.params.forEach(mark);
    mark(nodes.length);
    for (const e of nodes) {
      const pos=r.origins.get(e);
      need(r.origins.delete(e),"Expression lacks a physical MMB origin");
      inProof=pos>=r.begin;
      const slot=-1-e.head;
      if (slot>=r.params.length) mark(1+model.ops.length+graph.dummies[slot-r.params.length]);
      else if (e.head<0) { mark(0); mark(slot); }
      else { mark(1+e.head); for (const arg of e.args) mark(ids.get(arg)); }
      tags.push(put(tag));
    }
    inProof=false;
    mark(r.hyps.length); r.hyps.forEach(h=>mark(ids.get(h))); mark(ids.get(r.goal));
    if (r.kind===2) continue;
    mark(proofs.nodes.length);
    inProof=true;
    const link=e=>{ const a=tags[ids.get(e)]; put(identity(a,a)); };
    for (const p of proofs.nodes) {
      if (p.hypothesis!==undefined) { mark(0); mark(p.hypothesis); continue; }
      mark(1+p.callee); p.args.forEach(x=>mark(ids.get(x)));
      p.premises.forEach(x=>mark(proofs.ids.get(x))); mark(ids.get(p.proven));
      p.premises.forEach(x=>link(x.proven)); link(p.proven);
    }
    inProof=false; link(r.goal);
  }
  const count=encodeNat(out.length);
  if (size+count.length>certificateLimit) throw new VerificationLimit("Symbolic certificate exceeds output budget");
  if (audit) audit({proofWords,declarationWords,proofBytes,declarationBytes:size+count.length-proofBytes});
  return Buffer.concat([header,count,...out]);
}

// Read only the public surface and the XPR. For each call, walk just the
// callee's statement DAG, looking up applications already in the caller.
export function pinSymbolic(model,bytes,entries=layout(bytes)) {
  let at=0, visible=0;
  const rows=[];
  function entry() { need(at<entries.length,"Truncated symbolic certificate"); return entries[at++]; }
  function natural() {
    const e=entry(), [n,end]=readNat(bytes,e.start+1);
    need(bytes[e.start]===0 && end+3===e.end &&
         bytes[end]===8 && bytes[end+1]===0 && bytes[end+2]===0,"Invalid symbolic field");
    return n;
  }
  function mark() {
    const n=natural(); need(n<=BigInt(Number.MAX_SAFE_INTEGER),"Oversized symbolic index");
    return Number(n);
  }
  function many(n,f) {
    need(n<=entries.length-at,"Count exceeds remaining symbolic entries");
    return Array.from({length:n},(_,i)=>f(i));
  }
  function index(n) { const i=mark(); need(i<n,"Index outside symbolic scope"); return i; }
  function port(a,b) {
    const e=entry();
    need(bytes.subarray(e.classifier,e.end).equals(arrow(a,b)),"Wrong symbolic port classifier");
  }
  for (const expected of signature(model)) need(natural()===BigInt(expected),"Wrong symbolic public signature");
  while (visible<=model.wanted) {
    const kind=mark(), pub=kind===14 ? undefined : model.rows[visible];
    need(kind===14 || pub && (kind===2 || kind===6) && kind===pub.kind,"Wrong public assertion kind");
    const arity=mark();
    const formals=model.scoped ? many(arity,()=>unpack(natural())) : null;
    const binding=formals && new Scope(model,formals);
    const params=formals ? formals.map(d=>d.sort) : many(arity,()=>index(model.sorts.length));
    const visibleSorts=model.rows[visible].visibleSorts ?? model.sorts.length;
    need(params.every(s=>s<visibleSorts),"Forward formal sort");
    const nodes=[], ids=new Map(), tags=[], sorts=[];
    const sortOf=e=>binding ? binding.info.get(e).sort : e.head<0 ? params[-1-e.head] : model.ops[e.head].sort;
    const available=model.rows[visible].visibleOps ?? model.ops.length;
    many(mark(),()=>{
      const code=mark(); let e;
      if (!code) e=model.expr.parameter(index(params.length));
      else if (binding && code>model.ops.length) {
        const s=code-model.ops.length-1;
        need(s<visibleSorts && kind!==2,"Undeclared proof dummy");
        e=binding.dummy(s);
      } else {
        const op=model.ops[code-1]; need(op && code<=available,"Unknown symbolic constructor");
        const args=many(op.args.length,j=>{
          const k=index(nodes.length); need(sorts[k]===op.args[j],"Ill-sorted symbolic child"); return nodes[k];
        });
        e=model.expr.intern(code-1,args); binding?.application(e);
      }
      need(!ids.has(e),"Duplicate symbolic expression"); ids.set(e,nodes.length);
      nodes.push(e); sorts.push(sortOf(e)); tags.push(at);
      const t=entry(); need(bytes.subarray(t.start,t.end).equals(tag),"Wrong expression type declaration");
    });
    function prop() {
      const i=index(nodes.length); need(model.sorts[sorts[i]]&4,"Expected a provable sort"); return nodes[i];
    }
    const hyps=many(mark(),prop),goal=prop();
    if (binding) { for (const h of hyps) binding.publicExpression(h); binding.publicExpression(goal); }
    if (pub) {
      need(pub.params.length===params.length && pub.params.every((s,j)=>s===params[j]) &&
           (!binding || formals.every((d,i)=>pack(d)===pack(pub.formals[i]))) &&
           pub.goal===goal && pub.hyps.length===hyps.length && pub.hyps.every((h,j)=>h===hyps[j]),
           "Wrong public symbolic statement");
      ++visible;
    }
    const schema=collect([...hyps,goal],e=>e.args).nodes;
    const row={kind,params,hyps,goal,schema,formals,dummies:binding?.dummies,steps:[],public:pub ? visible-1 : undefined};
    if (kind!==2) {
      const steps=row.steps, label=e=>tags[ids.get(e)];
      many(mark(),()=>{
        const code=mark();
        if (!code) { const h=index(hyps.length); steps.push({h,goal:hyps[h]}); return; }
        need(code<=rows.length,"Forward symbolic call");
        const callee=rows[code-1];
        const args=many(callee.params.length,j=>{
          const k=index(nodes.length); need(sorts[k]===callee.params[j],"Ill-sorted symbolic actual"); return nodes[k];
        });
        binding?.theorem(callee.formals,args);
        const premises=many(callee.hyps.length,()=>index(steps.length)), claimed=prop();
        const sub=new Map();
        for (const e of callee.schema) {
          const v=e.head<0 ? args[-1-e.head] : model.expr.lookup(e.head,e.args.map(x=>sub.get(x)));
          need(ids.has(v),"Instantiated expression absent from caller"); sub.set(e,v);
        }
        premises.forEach((p,j)=>port(label(steps[p].goal),label(sub.get(callee.hyps[j]))));
        port(label(sub.get(callee.goal)),label(claimed));
        steps.push({callee:code-1,args,premises,goal:claimed});
      });
      need(steps.length,"Missing symbolic proof"); port(label(steps.at(-1).goal),label(goal));
    }
    rows.push(row);
  }
  need(at===entries.length,"Trailing symbolic entries");
  return rows;
}

// Operand order and public axiom identity survive opening the certificate.
// A model supplies a many-sorted algebra and one realizer per public axiom.
export function interpretSymbolic(rows,ops,laws,actuals,hypotheses) {
  need(!rows.at(-1).formals,"Use the scoped interpretation for binding declarations");
  function run(i,env,hs) {
    const row=rows[i];
    need(env.length===row.params.length && hs.length===row.hyps.length,"Wrong model arity");
    if (row.kind===2) return laws.get(row.public)(env,hs);
    const values=new Map(), proofs=[];
    for (const p of row.steps) {
      if (p.h!==undefined) { proofs.push(hs[p.h]); continue; }
      for (const e of collect(p.args.filter(x=>!values.has(x)),x=>x.args.filter(a=>!values.has(a))).nodes)
        values.set(e,e.head<0 ? env[-1-e.head] : ops[e.head](...e.args.map(a=>values.get(a))));
      proofs.push(run(p.callee,p.args.map(x=>values.get(x)),p.premises.map(j=>proofs[j])));
    }
    return proofs.at(-1);
  }
  return run(rows.length-1,actuals,hypotheses);
}
