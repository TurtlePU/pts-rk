import assert from "node:assert/strict";
import {headerLength} from "./xpr.mjs";
import {readNat} from "../nat.mjs";

// Interpret the postfix instructions as functions. Distinct arguments
// identify which hypothesis or axiom a checked proof actually returns.
export function erase(bytes, meanings = new Map()) {
  let at = headerLength(bytes);
  const nat = () => { const [v,end] = readNat(bytes,at); at=end; return Number(v); };
  function raw() {
    const tag=bytes[at++];
    if (tag<=1 || tag===5) nat(); else { raw(); raw(); }
  }
  let mark;
  function path() {
    raw();
    while (bytes[at++]) { mark ??= at; nat(); raw(); }
  }
  const globals=[], count=nat();
  for (let i=0; i<count; ++i) {
    const stack=[];
    for (let tag=bytes[at++]; tag!==8; tag=bytes[at++]) {
      if (tag===0) { const r=nat(); stack.push(() => r); }
      if (tag===1) { const n=nat(); stack.push(env => env.at(-1-n)); }
      if (tag===2) {
        const x=stack.pop(), f=stack.pop(); raw(); raw(); stack.push(env => f(env)(x(env)));
      }
      if (tag===3 || tag===4) {
        const b=stack.pop(); stack.pop();
        if (tag===3) raw();
        stack.push(env => x => b([...env,x]));
      }
      if (tag===5) { const n=nat(); stack.push(() => globals[n]); }
      if (tag===6) { stack.pop(); path(); path(); }
      if (tag===7) { const n=nat(), x=stack.pop(); stack.push(env => globals[n](x(env))); }
    }
    raw(); assert.equal(stack.length,1); globals.push(meanings.has(i) ? meanings.get(i) : stack[0]([]));
  }
  assert.equal(at,bytes.length); return {last:globals.at(-1), globals, mark};
}
