// Read just the public declarations and the checked relative proof. Each
// axiom slot becomes an independent parameter, including duplicate axioms.
import {readFileSync,writeFileSync} from "node:fs";
import {pathToFileURL} from "node:url";
import {verifyExplicit} from "../verification.mjs";
import {readPublic} from "./public.mjs";
import {taggedTheory} from "./tagged.mjs";
import {apply,arrow,close,lam,Library,pi,universe,variable} from "./xpr.mjs";

export function instantiateTagged(model, source) {
  const theory=taggedTheory(model), rows=theory.read(source);
  verifyExplicit(source);
  const W=variable(universe(0)), Pr=variable(arrow(W,universe(0)));
  const constants=model.ops.map(() => variable(W)), atoms=constants.map(c => apply(Pr,c));
  const type=r => r.from===undefined ? atoms[r.to] : arrow(atoms[r.from],atoms[r.to]);
  const axioms=theory.signature.map(r => variable(type(r))), params=[W,Pr,...constants,...axioms];
  const library=new Library(), lemmas=[];
  for (const r of rows) {
    const local=r.from===undefined ? undefined : variable(atoms[r.from]);
    const reference=j => j<axioms.length ? axioms[j] : apply(lemmas[j-axioms.length],...params);
    let body=r.fact===undefined ? local : reference(r.fact);
    for (const rule of r.uses) body=apply(reference(rule),body);
    if (local) body=lam(local,body);
    lemmas.push(library.add(close(params,body,lam),close(params,type(r),pi).term));
  }
  const result=library.encode();
  verifyExplicit(result);
  return result;
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  const [build,spec,name,input,out,...extra]=process.argv.slice(2);
  if (!out || extra.length) throw new Error("Usage: node instantiate-tagged.mjs BUILD SPEC.mm0 THEOREM TAGGED.xpr NEW-OUTPUT.xpr");
  const model=await readPublic(build,readFileSync(spec),Buffer.from(name));
  writeFileSync(out,instantiateTagged(model,readFileSync(input)),{flag:"wx"});
}
