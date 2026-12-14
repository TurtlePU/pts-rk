import {mkdirSync, writeFileSync} from "node:fs";
import {join} from "node:path";
import {pathToFileURL} from "node:url";
import {universe, variable, lam, apply, arrow, Library} from "../explicit/xpr.mjs";

export function chainSources(count) {
  const atoms = Array.from({length:count},(_,i) => "term c"+i+": wff;\n").join("");
  const prelude = "strict provable sort wff;\n"+atoms+"axiom seed: $ c0 $;\n";
  let spec=prelude, script=prelude, proof="seed";
  for (let i=1; i<count; ++i) {
    const rule="next"+(i-1), from="$ c"+(i-1)+" $", to="$ c"+i+" $";
    spec+="axiom "+rule+": "+from+" > "+to+";\n";
    script+="axiom "+rule+" (_h:"+from+"): "+to+";\n";
    proof="("+rule+" "+proof+")";
  }
  const theorem="theorem last: $ c"+(count-1)+" $";
  return {spec:spec+theorem+";\n",script:script+"pub "+theorem+" = '"+proof+";\n"};
}

export function groundChainModel(count,seedRank=7) {
  const model=new Library(), A=universe(0), B=arrow(A,A);
  for (let i=0; i<count; ++i) {
    const x=variable(i%2 ? B : A);
    model.add(lam(x,x));                     // Identifies the proposition's type.
  }
  model.add(universe(seedRank));             // A proof of c0.
  for (let i=1; i<count; ++i) {
    const x=variable(i%2 ? A : B);
    model.add(lam(x,i%2 ? lam(variable(A),x) : apply(x,A)));
  }
  return model.encode();
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  const [dir,n="64"]=process.argv.slice(2), count=Number(n);
  if (!dir || !Number.isInteger(count) || count<1 || count>255)
    throw new Error("Usage: node ground-chain.mjs NEW_DIRECTORY [1..255]");
  const {spec,script}=chainSources(count);
  mkdirSync(dir);
  writeFileSync(join(dir,"chain.mm0"),spec); writeFileSync(join(dir,"chain.mm1"),script);
  writeFileSync(join(dir,"model.xpr"),groundChainModel(count));
}
