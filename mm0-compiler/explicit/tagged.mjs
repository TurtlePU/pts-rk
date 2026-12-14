// A relative proof over distinct closed XPR types. The public reader admits
// only axiom/lemma citations, unary uses and the one possible local premise.
import {encodeNat,readNat} from "../nat.mjs";
import {layout} from "./xpr.mjs";

const join = (...parts) => Buffer.concat(parts);
function check(ok,message) { if (!ok) throw new Error(message); }

export function taggedTheory(model) {
  check(model.sorts.length===1 && model.sorts[0]===6 && model.ops.every(o => !o.args.length) &&
        model.rows.every(r => !r.params.length && r.hyps.length<=1),"Expected ground unary MM0");
  // M_i = Π _:𝒰_i. 𝒰₀. Its canonical inhabitant is λ _:𝒰_i. 𝒰₀.
  const atoms=model.ops.map((_,i) => {
    const u=join(Buffer.of(0),encodeNat(i)), z=Buffer.of(0,0);
    return {raw:join(Buffer.of(4),u,z),formation:join(u,z,Buffer.of(4)),witness:join(u,z,Buffer.of(3),z)};
  });
  const shape=r => ({from:r.hyps[0]?.head,to:r.goal.head});
  const type=({from,to}) => from===undefined ? atoms[to].raw : join(Buffer.of(4),atoms[from].raw,atoms[to].raw);
  const axioms=[], prefix=[], signature=[];
  for (const [i,r] of model.rows.slice(0,model.wanted).entries()) {
    if (r.kind!==2) continue;
    const row=shape(r), {from,to}=row;
    axioms[i]=signature.length; signature.push(row);
    if (from!==undefined) prefix.push(atoms[from].formation);
    prefix.push(atoms[to].witness);
    if (from!==undefined) prefix.push(Buffer.of(3),atoms[to].raw);
    prefix.push(Buffer.of(8),type(row));
  }
  const body=Buffer.concat(prefix), count=signature.length;
  const statement=r => type(shape(r));
  function read(bytes) {
    const entries=layout(bytes), last=entries.at(-1), first=entries[0].start;
    check(entries.length>count && bytes.subarray(first,entries[count].start).equals(body),"Different tagged public axioms");
    check(bytes.subarray(last.classifier,last.end).equals(statement(model.rows[model.wanted])),"Wrong tagged public theorem");
    const prior=[...signature], rows=[];
    for (const entry of entries.slice(count)) {
      let at=entry.classifier, end=entry.end;
      function take(expected) {
        check(at+expected.length<=end && bytes.subarray(at,at+expected.length).equals(expected),"Unexpected instruction in tagged proof");
        at+=expected.length;
      }
      function nat() {
        const [n,next]=readNat(bytes,at); at=next;
        check(at<=end && n<=BigInt(bytes.length+atoms.length),"Invalid tagged reference"); return Number(n);
      }
      function atom() {
        take(Buffer.of(4,0)); const i=nat(); take(Buffer.of(0,0));
        check(i<atoms.length,"Unknown tagged atom"); return i;
      }
      const unary=bytes[at+1]===4;
      if (unary) take(Buffer.of(4));
      const from=unary ? atom() : undefined, to=atom();
      check(at===end,"Unexpected tagged statement");
      at=entry.start; end=entry.classifier-1;
      if (unary) take(atoms[from].formation);
      let fact;
      if (unary && bytes[at]===1) take(Buffer.of(1,0));
      else {
        take(Buffer.of(5)); fact=nat();
        check(fact<prior.length && prior[fact].from===undefined,"Expected an earlier fact");
      }
      const uses=[];
      while (at<end && bytes[at]===7) {
        ++at; const j=nat();
        check(j<prior.length && prior[j].from!==undefined,"Expected an earlier unary rule"); uses.push(j);
      }
      if (unary) { take(Buffer.of(3)); take(atoms[to].raw); }
      check(at===end,"Tagged proofs consist of a premise or fact followed by unary uses");
      const row={from,to,fact,uses}; prior.push(row); rows.push(row);
    }
    return rows;
  }
  return {atoms,axioms,signature,statement,body,count,read};
}
