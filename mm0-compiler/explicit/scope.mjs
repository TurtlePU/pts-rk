// MMB v1 numbers bound positions in a telescope, skipping regular formals.
// Removing its one reserved bit leaves a complete descriptor in an XPR7 Nat.
const limit=1n<<55n;
export const descriptor=(sort,mask=0n,atom=false)=>({sort,mask,atom});
export const pack=d=>(d.mask<<8n) | BigInt(d.sort) | (d.atom?128n:0n);
export const unpack=w=>descriptor(Number(w&127n),w>>8n,Boolean(w&128n));

function need(ok,msg) { if (!ok) throw new Error(msg); }
export function frame(sorts,formals,result) {
  need(sorts.length<=128,"Too many MMB sorts");
  const atoms=[];
  let next=1n;
  function regular(d) {
    need(d.sort<sorts.length && d.mask>=0n && d.mask<next,"Invalid dependency descriptor");
  }
  for (const [i,d] of formals.entries()) {
    if (d.atom) {
      need(d.sort<sorts.length && !(sorts[d.sort]&2) && next<limit && d.mask===next,
           "Invalid bound formal");
      atoms.push(i); next<<=1n;
    } else regular(d);
  }
  if (result) { need(!result.atom,"Bound operation result"); regular(result); }
  return atoms;
}
export function binaryDescriptor(bytes,pos) {
  const word=bytes.readBigUInt64LE(pos), top=Number(word>>56n);
  need(!(word&limit),"Reserved MMB dependency bit");
  return descriptor(top&127,word&(limit-1n),Boolean(top&128));
}

// The theorem-call test uses occurrences, including bound-name occurrences.
// Closing a constructor argument has its own mask and its own lexical scope.
export class Scope {
  constructor(model,formals) {
    this.model=model;
    this.formals=formals;
    this.atoms=frame(model.sorts,formals);
    this.declared=(1n<<BigInt(this.atoms.length))-1n;
    this.info=new Map();
    this.dummies=[];
    for (const [i,d] of formals.entries()) this.info.set(model.expr.parameter(i),d);
  }
  dummy(sort) {
    const bit=1n<<BigInt(this.atoms.length+this.dummies.length);
    need(sort>=0 && sort<this.model.sorts.length && !(this.model.sorts[sort]&10) && bit<limit,
         "Invalid proof dummy sort or exhausted MMB atom bits");
    const e=this.model.expr.parameter(this.formals.length+this.dummies.length);
    this.dummies.push(sort); this.info.set(e,descriptor(sort,bit,true));
    return e;
  }
  application(e) {
    if (this.info.has(e)) return;
    const op=this.model.ops[e.head];
    let mask=0n;
    e.args.forEach((v,i)=>{
      const got=this.info.get(v), want=op.formals[i];
      need(got && got.sort===want.sort && (!want.atom || got.atom),"Invalid scoped constructor operand");
      mask|=got.mask;
    });
    this.info.set(e,descriptor(op.sort,mask));
  }
  theorem(formals,args) {
    const atoms=[];
    let earlier=0n;
    for (const [i,d] of formals.entries()) {
      const actual=this.info.get(args[i]);
      need(actual && actual.sort===d.sort,"Ill-sorted scoped theorem actual");
      if (d.atom) {
        need(actual.atom && !(earlier&actual.mask),"Theorem bound argument is not fresh");
        atoms.push(actual.mask);
      } else {
        for (let j=0;j<atoms.length;++j)
          need((d.mask&(1n<<BigInt(j))) || !(atoms[j]&actual.mask),"Disjoint variable violation");
      }
      earlier|=actual.mask;
    }
  }
  publicExpression(e) {
    need(!(this.info.get(e).mask & ~this.declared),"Proof dummy escaped into a statement");
  }
}
