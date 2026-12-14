import {frame,pack,Scope,unpack} from "./scope.mjs";
import {Expressions} from "./nonbinding.mjs";
import {need} from "./conversion-source.mjs";

const sameFrame=(a,b)=>a.length===b.length && a.every((x,i)=>pack(x)===pack(b[i]));

// Match the schema against the offered DAG. A repeated node is compared
// once, also when a UTermSave contains an older UDummy.
export function matchDefinition(root,offered,actuals,dummies,scope,scans) {
  const todo=[[root,offered]], memo=new Map();
  let used=0n;
  for (const e of actuals) used|=scope.info.get(e).mask;
  while (todo.length) {
    const [p,e]=todo.pop();
    if(scans) ++scans.unfoldNodes;
    if (memo.has(p)) { need(memo.get(p)===e,"Inconsistent shared definition operand"); continue; }
    memo.set(p,e);
    if (p.head>=0) {
      if(scans) scans.unfoldEdges+=p.args.length;
      need(e && p.head===e.head && p.args.length===e.args.length,"Incorrect unfolding head or arity");
      for (let i=0;i<p.args.length;++i) todo.push([p.args[i],e.args[i]]);
    } else {
      const i=-1-p.head;
      if (i<actuals.length) need(e===actuals[i],"Incorrect unfolding substitution");
      else {
        const d=scope.info.get(e);
        need(d?.atom && d.sort===dummies[i-actuals.length] && !(d.mask&used),"Definition dummy is not fresh");
        used|=d.mask;
      }
    }
  }
}

// Read a prefix declaration once, keeping the identity of every saved node.
// For a definition track free dependency bits as well as syntactic occurrence.
function decodeSchema(model,formals,words,def) {
  const scope=new Scope(model,formals), slots=formals.map((_,i)=>model.expr.parameter(i));
  const free=new Map(slots.map((v,i)=>[v,formals[i].mask])), roots=[], stack=[], order=[], done=new Set();
  function finish(e) {
    for (;;) {
      if (!done.has(e)) { done.add(e); order.push(e); }
      if (!stack.length) { roots.push(e); return; }
      const top=stack.at(-1), op=model.ops[top.h];
      top.xs.push(e);
      if (top.xs.length!==op.args.length) return;
      stack.pop(); e=build(top);
    }
  }
  function build({h,xs,saved}) {
    const op=model.ops[h], e=model.expr.intern(h,xs);
    scope.application(e);
    if (def && !free.has(e)) {
      let fv=0n;
      const atoms=[];
      op.formals.forEach((d,i)=>{
        if (d.atom) {
          atoms.push(free.get(xs[i]));
          if (d.mask&op.result.mask) fv|=atoms.at(-1);
        } else {
          let allowed=free.get(xs[i]);
          atoms.forEach((a,j)=>{if (d.mask&(1n<<BigInt(j))) allowed&=~a;});
          fv|=allowed;
        }
      });
      free.set(e,fv);
    }
    if (saved>=0) slots[saved]=e;
    return e;
  }
  let delimiter=true;
  for (const word of words) {
    const code=word%64, id=Math.floor(word/64);
    if (code===54) {
      need(!def && !id && !stack.length && !delimiter && roots.length,"Malformed hypothesis delimiter");
      delimiter=true; continue;
    }
    need(delimiter || stack.length,"Extra schema root"); delimiter=false;
    if (code===48 || code===49) {
      const op=model.ops[id]; need(op,"Forward schema operation");
      const top={h:id,xs:[],saved:code===49?slots.push(null)-1:-1};
      if (op.args.length) stack.push(top); else finish(build(top));
    } else if (code===50) {
      const e=slots[id]; need(e,"Unfinished unifier reference"); finish(e);
    } else {
      need(def && code===51,"Unexpected schema instruction");
      const e=scope.dummy(id); slots.push(e); free.set(e,scope.info.get(e).mask); finish(e);
    }
  }
  need(!stack.length && !delimiter && roots.length,"Incomplete declaration schema");
  if (!def) for (const e of roots) need(model.sorts[scope.info.get(e).sort]&4,"Unprovable statement");
  return {goal:roots[0],hyps:roots.slice(1).reverse(),schema:order,scope,
          dummies:scope.dummies,fv:free.get(roots[0])};
}

function fromPublic(state,e,memo) {
  if (memo.has(e)) return memo.get(e);
  const stack=[[e,false]], {model,publicOps}=state;
  while (stack.length) {
    const [x,ready]=stack.pop();
    if (memo.has(x)) continue;
    if (x.head<0) memo.set(x,model.expr.parameter(-1-x.head));
    else if (ready) {
      const h=publicOps[x.head]; need(h!==undefined,"Forward public operator");
      memo.set(x,model.expr.intern(h,x.args.map(a=>memo.get(a))));
    } else { stack.push([x,true]); for (const a of x.args) stack.push([a,false]); }
  }
  return memo.get(e);
}

export function start(publicModel,scans) {
  return {publicModel,scans,model:{scoped:true,expr:new Expressions(),ops:[],sorts:[],rows:[]},
    rows:[],publicOps:[],visible:0,judgments:0,hiddenBodies:false};
}

export function declaration(state,record) {
  const {publicModel:pub,model,rows,publicOps}=state, {kind}=record;
  if (kind!==13 && kind!==14) need(pub.order[state.visible++]===kind,"Wrong public declaration order");
  if (kind===4) {
    need(pub.sorts[model.sorts.length]===record.flags,"Wrong public sort flags");
    model.sorts.push(record.flags); return;
  }
  const formals=record.ds.map(unpack), params=formals.map(d=>d.sort);
  if (kind===5 || kind===13) {
    const result=unpack(record.result), h=model.ops.length;
    frame(model.sorts,formals,result);
    need(!(model.sorts[result.sort]&1) && (kind===5 || record.body),"Invalid operation declaration");
    const op={formals,args:params,result,sort:result.sort,def:record.body!==null};
    let body;
    if (op.def) {
      body=decodeSchema(model,formals,record.body,true);
      need(body.scope.info.get(body.goal).sort===result.sort && !(body.fv&~result.mask),
           "Definition body escapes its declared result dependencies");
      op.body=body.goal; op.dummies=body.dummies;
    }
    if (kind===5) {
      const p=pub.ops[publicOps.length];
      need(p && p.def===op.def && sameFrame(p.formals,formals) && pack(p.result)===record.result,
           "Wrong public operation signature");
      if (p.body) {
        const expected=fromPublic(state,p.body,new Map());
        matchDefinition(expected,op.body,formals.map((_,i)=>model.expr.parameter(i)),p.dummies,body.scope);
      } else if (p.def) state.hiddenBodies=true;
      publicOps.push(h);
    }
    model.ops.push(op); return;
  }
  need([2,6,14].includes(kind),"Unknown declaration");
  const {goal,hyps,schema,scope}=decodeSchema(model,formals,record.schema,false);
  const row={kind,formals,params,hyps,goal,schema,steps:[],dummies:scope.dummies};
  if (kind!==14) {
    const i=state.judgments++, p=pub.rows[i], memo=new Map();
    need(p && p.kind===kind && sameFrame(p.formals,formals) && fromPublic(state,p.goal,memo)===goal &&
      p.hyps.length===hyps.length && hyps.every((e,j)=>fromPublic(state,p.hyps[j],memo)===e),
      "Wrong public conversion statement");
    row.public=i; model.rows.push(row);
  }
  const plan=kind===2?null:proof(model,rows,row,scope,record.program,state.scans);
  rows.push(row);
  if (state.judgments>pub.wanted) model.wanted=pub.wanted;
  return plan;
}

// A cast becomes usable only after its obligations and the whole proof
// have finished. At that point its equivalence class is a connected
// component. Each endpoint and each of the two edge incidences is read once.
function transportClasses(gates) {
  const graph=new Map(), representative=new Map();
  function add(a,b) { if(!graph.has(a)) graph.set(a,[]); graph.get(a).push(b); }
  for(const {a,b,transport} of gates) if(transport) { add(b,a); add(a,b); }
  for(const label of graph.keys()) {
    if(representative.has(label)) continue;
    const pending=[label]; representative.set(label,label);
    while(pending.length) for(const b of graph.get(pending.pop())) {
      if(!representative.has(b)) { representative.set(b,label); pending.push(b); }
    }
  }
  return e=>representative.get(e);
}

function proof(model,rows,row,scope,program,scans) {
  const stack=[], heap=row.formals.map((_,i)=>model.expr.parameter(i));
  const gates=[], steps=row.steps;
  let hyps=0;
  const expression=()=>{ const e=stack.pop(); need(e?.head!==undefined,"Expected expression"); return e; };
  const derivation=()=>{ const p=stack.pop(); need(p?.step!==undefined,"Expected proof"); return p; };
  const obligation=()=>{ const p=stack.pop(); need(p?.pending,"Expected conversion obligation"); return p; };
  function append(step) { steps.push(step); return {step:steps.length-1,goal:step.goal}; }
  function take(n,f) { need(n<=stack.length,"Operand stack underflow"); return Array.from({length:n},f).reverse(); }
  for (const word of program) {
    const code=word%64,id=Math.floor(word/64);
    if (code>=22) need(!id,"Unexpected proof operand");
    switch(code) {
    case 16: case 17: {
      const op=model.ops[id]; need(op,"Forward term");
      const e=model.expr.intern(id,take(op.args.length,expression));
      scope.application(e); stack.push(e); if (code===17) heap.push(e); break;
    }
    case 18: {
      const v=heap[id]; need(v,"Invalid saved reference");
      if (v.saved) {
        const p=obligation(); need(p.a===v.a && p.b===v.b,"Saved conversion endpoints differ");
      } else stack.push(v);
      break;
    }
    case 19: { const e=scope.dummy(id); stack.push(e); heap.push(e); break; }
    case 20: case 21: {
      const c=rows[id]; need(c,"Forward theorem");
      const goal=expression(), args=take(c.params.length,expression), ps=take(c.hyps.length,derivation);
      scope.theorem(c.formals,args);
      if(scans) { ++scans.calls; scans.callNodes+=c.schema.length; }
      const sub=new Map();
      for (const e of c.schema) {
        const v=e.head<0?args[-1-e.head]:model.expr.lookup(e.head,e.args.map(x=>sub.get(x)));
        need(scope.info.has(v),"Required theorem expression absent from caller"); sub.set(e,v);
      }
      ps.forEach((p,i)=>gates.push({a:p.goal,b:sub.get(c.hyps[i])}));
      gates.push({a:goal,b:sub.get(c.goal)});
      const p=append({goal,callee:id,args,premises:ps.map(p=>p.step)});
      stack.push(p); if (code===21) heap.push(p); break;
    }
    case 22: {
      const goal=expression(); need(hyps<row.hyps.length,"Too many hypotheses");
      gates.push({a:goal,b:row.hyps[hyps]}); heap.push(append({h:hyps++,goal})); break;
    }
    case 23: {
      const p=derivation(), a=expression(), b=p.goal;
      need(scope.info.get(a).sort===scope.info.get(b).sort,"Ill-sorted conversion");
      stack.push(append({goal:a,cast:p.step}),{pending:true,a,b});
      gates.push({a:b,b:a,transport:true}); break;
    }
    case 24: { const {a,b}=obligation(); need(a===b,"Reflexivity endpoints differ"); break; }
    case 25: { const {a,b}=obligation(); stack.push({pending:true,a:b,b:a}); break; }
    case 26: {
      const {a,b}=obligation();
      need(a.head>=0 && a.head===b.head,"Congruence heads differ");
      for (let i=a.args.length-1;i>=0;--i) {
        need(!model.ops[a.head].formals[i].atom || a.args[i]===b.args[i],"Distinct binder names");
        stack.push({pending:true,a:a.args[i],b:b.args[i]});
      }
      break;
    }
    case 27: {
      const expanded=expression(),{a,b}=obligation(),op=model.ops[a.head];
      need(op?.def,"Unfold requires a definition");
      if(scans) ++scans.unfolds;
      matchDefinition(op.body,expanded,a.args,op.dummies,scope,scans); stack.push({pending:true,a:expanded,b}); break;
    }
    case 28: { const p=obligation(); stack.push({saved:true,a:p.a,b:p.b},p); break; }
    case 30: { const p=stack.pop(); need(p?.saved,"Expected completed conversion cut"); heap.push(p); break; }
    case 31: {
      const v=stack.at(-1); need(v && !v.pending,"Cannot save a pending obligation"); heap.push(v); break;
    }
    default: throw new Error("Unsupported conversion proof instruction "+code);
    }
  }
  const p=derivation();
  need(hyps===row.hyps.length && !stack.length,"Unfinished proof or conversion");
  gates.push({a:p.goal,b:row.goal}); row.last=p.step;
  return {gates,root:transportClasses(gates)};
}
