const sort="strict provable sort wff; term g:wff;\n";
const axioms="axiom seed (T:wff) (_h:$ g $): $ T $; axiom use (T:wff) (_h:$ T $): $ g $; axiom merge (_h _i:$ g $): $ g $;\n";

// Actual argument j and proposed expansion k+j are different at every use.
// The source stores the whole spine once, and every later use adds one node.
export function shiftedUnfoldings(k,r) {
  const xs=[],chain=[];let heap=0;
  const put=(op,i=0)=>xs.push([op,i]), term=h=>{put(17,h);return heap++;};
  chain.push(term(0));put(22);const hyp=heap++;
  for(let j=0;j<r;++j) {
    put(18,chain[j]);const folded=term(2);put(18,hyp);
    put(18,chain.at(-1));do {chain.push(term(1));} while(chain.length<=k+j);
    put(18,chain[k+j]);put(20,0);put(23);put(18,chain[k+j]);put(27);put(24);
    put(18,folded);put(18,chain[0]);put(20,1);
    if(j){put(18,chain[0]);put(20,2);}
  }
  const decl=sort+"term step:wff > wff; def wrap (T:wff):wff = $ "+"step ( ".repeat(k)+"T"+" )".repeat(k)+" $;\n"+axioms;
  return {decl,commands:xs};
}
export function shortCalls(repeats) {
  const decl=sort+"axiom hop (h:$ g $): $ g $;\n";
  const commands=[[17,0],[22,0],[18,1]]; // save g, introduce the hypothesis, retrieve it
  for(let i=0;i<repeats;++i) commands.push([18,0],[20,0]);
  return {decl,commands};
}

// The one-level body has width children, all references to the same argument.
export function wideUnfoldings(width,repeats) {
  const decl=sort+"term fan:"+"wff > ".repeat(width)+"wff; def wrap (T:wff):wff = $ fan "+
    "T ".repeat(width)+"$;\n"+axioms;
  const commands=[[17,0],[22,0]]; // the heap contains g and the hypothesis
  for(let j=0;j<repeats;++j) {
    if(j===0) commands.push([18,0],[17,2]); // save wrap(g) in slot 2
    else commands.push([18,2]);
    commands.push([18,1]);
    if(j===0) {
      for(let i=0;i<width;++i) commands.push([18,0]);
      commands.push([17,1]); // save fan(g,...,g) in slot 3
    } else commands.push([18,3]);
    commands.push([18,3],[20,0],[23,0],[18,3],[27,0],[24,0],
      [18,2],[18,0],[20,1]);
    if(j) commands.push([18,0],[20,2]);
  }
  return {decl,commands};
}
