// The public reader consumes MM0 declarations only. Both the verifier and the
// reader see the same immutable snapshot of the resolved import graph.
import {realpathSync} from "node:fs";
import {dirname,resolve} from "node:path";
import {readBounded,releaseLimits,budget} from "../verification.mjs";
import {descriptor,frame,pack} from "./scope.mjs";
import {Expressions} from "./nonbinding.mjs";

// Keep a leading BOM visible to the MM0 lexer.
const utf8=new TextDecoder("utf-8",{fatal:true,ignoreBOM:true});
function need(ok,msg) { if (!ok) throw new Error(msg); }
function* lex(text) {
  need(!text.includes("\0"),"Null character in MM0 source");
  const re=/[ \n]+|--[^\n]*|\$[^$]*\$|"[^"\n]*"|[A-Za-z_][A-Za-z_0-9]*|[0-9]+|[(){}:;>.=*]/gy;
  for (let at=0;at<text.length;) {
    const m=re.exec(text); need(m,"Invalid MM0 token at "+at); at=re.lastIndex;
    if (!/^[ \n]|^--/.test(m[0])) yield {word:m[0],start:m.index,end:at};
  }
}
function* tokens(text) { for (const t of lex(text)) yield t.word; }
// A yielded child resumes its parent with the child's return value. Source
// nesting occupies a checked heap stack, including across imported files.
function descend(root, depth) {
  const stack=[root]; let value;
  while (stack.length) {
    const step=stack.at(-1).next(value);
    if (step.done) { stack.pop(); value=step.value; }
    else { budget(stack.length+1,depth,"Public parser depth"); stack.push(step.value); value=undefined; }
  }
  return value;
}

export function resolvePublic(path,limits=releaseLimits()) {
  const seen=new Set(), active=new Set(), paths=[], chunks=[];
  let size=0;
  function* visit(file) {
    file=realpathSync(file);
    need(!active.has(file),"Circular MM0 import");
    if (seen.has(file)) return;
    seen.add(file); active.add(file); paths.push(file);
    const bytes=readBounded(file,limits.input-size);
    size+=bytes.length;
    const text=utf8.decode(bytes);
    let statement=[], start=0, from=0;
    for (const t of lex(text)) {
      if (!statement.length) start=t.start;
      statement.push(t.word);
      if (t.word!==";") continue;
      if (statement[0]==="import") {
        need(statement.length===3 && statement[1].startsWith('"'),"Invalid MM0 import");
        chunks.push(text.slice(from,start),"\n");
        yield visit(resolve(dirname(file),statement[1].slice(1,-1)));
        chunks.push("\n"); from=t.end;
      }
      statement=[];
    }
    need(!statement.length,"Unterminated MM0 declaration");
    chunks.push(text.slice(from)); active.delete(file);
  }
  descend(visit(path),limits.depth);
  const bytes=Buffer.from(chunks.join(""));
  budget(bytes.length,limits.input,"Resolved MM0 text");
  return {bytes,paths};
}

export function symbolicPublic(input,theorem,scoped=false,definitions=false,limits=releaseLimits()) {
  const text=typeof input==="string"?input:utf8.decode(input);
  const stream=[...tokens(text)], expr=new Expressions();
  let at=0,wanted=-1;
  const sortNames=new Map(), opNames=new Map(), laws=new Set(), sorts=[], ops=[], rows=[], order=[];
  const prefix=new Map(), infix=new Map(), left=new Set(), right=new Set(), coercions=new Map();
  const precedences=new Map(), rightAssociative=new Map();
  const max=65535, flags=new Map([["pure",1],["strict",2],["provable",4],["free",8]]);
  const peek=()=>stream[at], take=()=>{ need(at<stream.length,"Unexpected end of MM0 source"); return stream[at++]; };
  function eat(t) { if (peek()!==t) return false; ++at; return true; }
  function expect(t) { need(eat(t),"Expected MM0 token "+t); }
  function name(allowBlank=false) {
    const n=take();
    need(/^[A-Za-z_][A-Za-z_0-9]*$/.test(n) && (allowBlank || n!=="_"),
         "Expected MM0 name at "+stream.slice(Math.max(0,at-7),at).join(" "));
    return n;
  }
  function get(map,key) { need(map.has(key),"Unknown MM0 name "+key); return map.get(key); }
  function fresh(map,key,i) { need(!map.has(key),"Duplicate MM0 name "+key); map.set(key,i); }
  function math() { const t=take(); need(t.startsWith("$"),"Expected MM0 math string"); return t.slice(1,-1); }
  function mathWords() { return math().match(/[^ \n]+/g) ?? []; }
  function agree(map,key,value,message) {
    need(!map.has(key) || map.get(key)===value,message);
    map.set(key,value);
  }
  function prec() {
    const t=take();
    if (t==="max") return max;
    // mm0-c checks its u16 accumulator before appending the last decimal digit.
    const p=Number(t);
    need(/^\d+$/.test(t) && p<10*Math.floor(max/10),"Invalid numeric notation precedence");
    return p;
  }
  function atom() {
    const ts=mathWords();
    need(ts.length===1 && ts[0]!=="(" && ts[0]!==")","Expected one non-parenthesis notation token");
    return ts[0];
  }
  function notationPrec(token) {
    const p=prec();
    agree(precedences,token,p,"Conflicting precedence for "+token);
    return p;
  }
  function associate(p,right) { agree(rightAssociative,p,right,"Conflicting associativity at precedence "+p); }
  function literal() { expect("("); const token=atom(); expect(":"); const p=notationPrec(token); expect(")"); return {token,p}; }
  function mathTokens(s) {
    const a=[]; let w="";
    function flush() { if (w) a.push(w); w=""; }
    for (const c of s) {
      if (c===" " || c==="\n") { flush(); continue; }
      if (right.has(c)) flush();
      w+=c; if (left.has(c)) flush();
    }
    flush(); return a;
  }
  function declaration(kind) {
    const def=kind==="def", law=kind==="axiom" || kind==="theorem";
    const vars=new Map(), params=[], formals=[], hyps=[], dummies=[], dummyNames=new Set(), dummySorts=[];
    let next=1n;
    const sortOf=e=>e.head<0 ? (params[-1-e.head] ?? dummySorts[-1-e.head-params.length]) : ops[e.head].sort;
    function coerce(e,to) {
      const from=sortOf(e);
      if (from===to || to===-1 && (sorts[from]&4)) return e;
      const path=get(coercions,from+","+to);
      for (const op of path) e=expr.intern(op,[e]);
      return e;
    }
    function expression(expected=-1) {
      const ts=mathTokens(math()); let j=0;
      function* parse(p) {
        const t=ts[j++], rule=prefix.get(t); let e;
        if (t==="(") { e=yield parse(0); need(ts[j++]===")","Expected closing math parenthesis"); }
        else if (rule) {
          need(rule.p>=p,"Prefix precedence mismatch"); const args=[];
          for (const item of rule.items) {
            if (item.token!==undefined) need(ts[j++]===item.token,"Expected notation literal "+item.token);
            else args[item.arg]=coerce(yield parse(item.p),ops[rule.id].args[item.arg]);
          }
          e=expr.intern(rule.id,args);
        } else if (vars.has(t)) e=expr.parameter(vars.get(t));
        else {
          const id=get(opNames,t), o=ops[id]; need(!o.args.length || p<=1024,"Application precedence mismatch");
          const args=[];
          for (const s of o.args) args.push(coerce(yield parse(max),s));
          e=expr.intern(id,args);
        }
        while (infix.has(ts[j]) && infix.get(ts[j]).p>=p) {
          const {id,p:q,rightAssoc}=infix.get(ts[j++]), [a,b]=ops[id].args;
          e=expr.intern(id,[coerce(e,a),coerce(yield parse(q+(rightAssoc?0:1)),b)]);
        }
        return e;
      }
      const e=coerce(descend(parse(0),limits.depth),expected);
      need(j===ts.length,"Trailing public expression"); return e;
    }
    function param(n,d) {
      need(!hyps.length,"Parameter after a hypothesis");
      if (n!=="_") fresh(vars,n,params.length);
      params.push(d.sort); formals.push(d);
    }
    function type() {
      const sort=get(sortNames,name()); let mask=0n;
      while (scoped && /^[A-Za-z_]/.test(peek() ?? "")) {
        const d=formals[get(vars,name())];
        need(d.atom,"Expected a bound dependency"); mask|=d.mask;
      }
      return descriptor(sort,mask);
    }
    while (peek()==="(" || scoped && peek()==="{") {
      const atom=take()==="{", end=atom?"}":")", ns=[];
      while (!eat(":")) {
        const dummy=def && eat(".");
        ns.push({name:name(true),dummy});
      }
      if (peek()?.startsWith("$")) {
        need(law && !atom,"Expected a regular hypothesis binder in an axiom or theorem");
        const h=expression(); ns.forEach(()=>hyps.push(h));
      } else {
        const d=type(); need(!atom || !d.mask,"Dependencies on a bound formal");
        for (const {name:n,dummy} of ns) {
          if (dummy) {
            need(!d.mask,"Dependencies on a definition dummy");
            if (n!=="_") {
              need(!dummyNames.has(n) && !vars.has(n),"Repeated definition variable");
              dummyNames.add(n);
            }
            dummies.push([n,d.sort]); continue;
          }
          need(!dummyNames.has(n),"Repeated definition variable");
          param(n,atom?descriptor(d.sort,next,true):d);
          if (atom) next<<=1n;
        }
      }
      expect(end);
    }
    expect(":");
    for (;;) {
      if (peek()?.startsWith("$")) {
        need(law,"Only an axiom or theorem can assert a formula");
        const goal=expression();
        if (!eat(">")) { frame(sorts,formals); return {params,formals,hyps,goal,vars}; }
        hyps.push(goal);
      } else {
        const result=type();
        if (!eat(">")) {
          frame(sorts,formals,result);
          for (const [n,s] of dummies) {
            if (n!=="_") fresh(vars,n,params.length+dummySorts.length);
            dummySorts.push(s);
          }
          const body=def && eat("=") ? expression(result.sort) : undefined;
          return {params,formals,hyps,sort:result.sort,result,vars,body,dummySorts};
        }
        param("_",result);
      }
    }
  }
  function addCoercion(id,a,b) {
    const paths=[...coercions].map(([key,path])=>[...key.split(",").map(Number),path]);
    const before=[[a,[]],...paths.filter(x=>x[1]===a).map(([s,,p])=>[s,p])];
    const after=[[b,[]],...paths.filter(x=>x[0]===b).map(([,s,p])=>[s,p])];
    for (const [s,l] of before) for (const [t,r] of after) {
      need(s!==t && !coercions.has(s+","+t),"Ambiguous or cyclic coercion");
      coercions.set(s+","+t,[...l,id,...r]);
    }
  }
  while (at<stream.length) {
    let k=take(), mask=0;
    while (flags.has(k)) { mask|=flags.get(k); k=take(); }
    need(!mask || k==="sort","Unexpected sort modifier");
    if (k==="sort") {
      const i=sorts.length; fresh(sortNames,name(),i); sorts.push(mask); order.push(4);
      if (mask&4) coercions.set(i+",-1",[]);
    } else if (k==="term" || definitions && k==="def" || k==="axiom" || k==="theorem") {
      const n=name(), d=declaration(k);
      if (k==="term" || k==="def") {
        need(d.sort!==undefined && !d.hyps.length,"Invalid term signature");
        need(!scoped || !(sorts[d.sort]&1),"Primitive in a pure sort");
        fresh(opNames,n,ops.length); ops.push({sort:d.sort,args:d.params,formals:d.formals,result:d.result,def:k==="def",body:d.body,dummies:d.dummySorts}); order.push(5);
      } else {
        need(d.goal && !laws.has(n),"Invalid assertion declaration"); laws.add(n);
        const kind=k==="axiom"?2:6; order.push(kind);
        if (n===theorem && kind===6) wanted=rows.length;
        rows.push({kind,params:d.params,formals:d.formals,hyps:d.hyps,goal:d.goal,visibleOps:ops.length,visibleSorts:sorts.length});
      }
    } else if (k==="delimiter") {
      const ls=mathWords(), rs=peek()===";"?ls:mathWords();
      for (const [ds,set] of [[ls,left],[rs,right]]) for (const c of ds) {
        need(Buffer.byteLength(c)===1,"Expected a one-byte MM0 delimiter"); set.add(c);
      }
    } else if (["prefix","infixl","infixr"].includes(k)) {
      const id=get(opNames,name()); expect(":"); const t=atom(); expect("prec"); const p=notationPrec(t);
      if (k==="prefix") {
        const args=ops[id].args;
        if (args.length) associate(p,true);
        prefix.set(t,{id,p,items:args.map((_,arg)=>({arg,p:arg===args.length-1?p:max}))});
      } else {
        need(ops[id].args.length===2 && p<max,"Invalid infix declaration");
        const rightAssoc=k==="infixr"; associate(p,rightAssoc);
        infix.set(t,{id,p,rightAssoc});
      }
    } else if (k==="coercion") {
      const id=get(opNames,name()); expect(":"); const a=get(sortNames,name());
      expect(">"); const b=get(sortNames,name());
      need(ops[id].sort===b && String(ops[id].args)===String([a]),"Invalid coercion signature");
      addCoercion(id,a,b);
    } else if (k==="notation") {
      const id=get(opNames,name()), d=declaration(k);
      need(d.sort===ops[id].sort && String(d.formals.map(pack))===String(ops[id].formals.map(pack)) && pack(d.result)===pack(ops[id].result),"Wrong notation signature");
      expect("="); const {token,p}=literal(),items=[],used=new Set();
      while (peek()!==";") {
        if (peek()==="(") items.push(literal());
        else { const arg=get(d.vars,name()); need(!used.has(arg),"Repeated notation argument"); used.add(arg); items.push({arg}); }
      }
      need(used.size===d.params.length,"Missing notation argument");
      items.forEach((v,j)=>{
        if (v.arg===undefined) return;
        const next=items[j+1];
        if (!next) { v.p=p; associate(p,true); }
        else if (next.arg!==undefined) v.p=max;
        else { need(next.p<max,"Expected finite precedence after a notation argument"); v.p=next.p+1; }
      });
      prefix.set(token,{id,p,items});
    } else throw new Error("Unsupported symbolic MM0 declaration "+k);
    expect(";");
  }
  need(wanted>=0,"Unknown public theorem "+theorem);
  return {expr,sorts,ops,rows,order,wanted,scoped,definitions};
}
