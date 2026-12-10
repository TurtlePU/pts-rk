import assert from "node:assert/strict";
import {execFileSync} from "node:child_process";
import {mkdirSync, readFileSync, writeFileSync} from "node:fs";
import {join} from "node:path";
import {readPackage} from "../../hilbert-reader/read.mjs";
import {verifySource} from "../../verification.mjs";
import {app, encode, lam, pi, u0, u1} from "../target.mjs";

const [compiler, reader, out] = process.argv.slice(2);
const base = readFileSync(new URL("../../rocq/theories/CombinatoryLogic-rk/CombinatoryPTS-rk.mm0", import.meta.url));
const rules = Array.from(base.toString().matchAll(/^axiom (\w+)/gm), m => m[1]);
assert.equal(rules.length, 55);
const names = join(out,"rules.txt");
writeFileSync(names,rules.join("\n"));
const k = [["A",u1],["B",u0],["x","A"],["y","B"]];
const s = [["A",u0],["B",pi([["x","A"]],u1)],
  ["C",pi([["x","A"],["y",app("B","x")]],u0)],
  ["f",pi([["x","A"],["y",app("B","x")]],app("C","x","y"))],
  ["g",pi([["x","A"]],app("B","x"))],["x","A"]];
const p = [["A",u0],["B",pi([["x","A"]],u1)]];
const examples = [
  ["K1",lam(k,"x"),pi(k,"A"),"coreK"],
  ["S1",lam(s,app("f","x",app("g","x"))),pi(s,app("C","x",app("g","x"))),"coreS"],
  ["K12",pi(k.slice(0,2),Buffer.from([0,2,0])),u1,"sortK2p"],
  ["P1",lam(p,pi([["x","A"]],app("B","x"))),pi(p,u1),"coreP"],
  ["UniformI",lam([["A",u0],["x","A"]],"x"),pi([["A",u0],["x","A"]],"A"),"coreI"]
];
for (const [i,[name,m,t,rule]] of examples.entries()) {
  const dir = join(out,name);
  mkdirSync(dir);
  const [claim,proof,count] = execFileSync(join(out,"producer"),[names,String(i)],{encoding:"utf8"}).trim().split("\n");
  assert.ok(proof.includes("(! " + rule + " "));
  const header = "theorem certified: $ " + claim + " $";
  const spec = Buffer.concat([base,Buffer.from("\n" + header + ";\n")]);
  writeFileSync(join(dir,"reference.mm0"),base);
  writeFileSync(join(dir,"theorem.mm0"),spec);
  writeFileSync(join(dir,"theorem.mm1"),'import "reference.mm0";\npub ' + header + " = '" + proof + ";\n");
  execFileSync(process.env.MM0RS || "mm0-rs",["compile","--strip","-W","theorem.mm1","theorem.mmb"],{cwd:dir});
  const binary = readFileSync(join(dir,"theorem.mmb"));
  const pin = join(dir,"expected.bin"), expected = Buffer.concat([encode(m),encode(t)]);
  writeFileSync(pin,expected);
  const got = await readPackage(compiler,reader,spec,binary,"certified",pin);
  assert.deepEqual(got.pair,expected);
  writeFileSync(join(dir,"readback.bin"),got.pair);
  if (name === "K1") {
    const wrong = join(dir,"wrong.bin");
    writeFileSync(wrong,Buffer.concat([encode(lam(k,"y")),encode(t)]));
    await assert.rejects(readPackage(compiler,reader,spec,binary,"certified",wrong),/read/);
    const changed = claim.replace("(lam (v (s z)) (v (s z)))","(lam (v (s z)) (v z))");
    assert.notEqual(changed,claim);
    assert.throws(() => verifySource(Buffer.from(spec.toString().replace(claim,changed)),binary,true), /MM0 rejected/);
  }
  console.log(name + " passed with " + count + " generated calls, " + binary.length + " MMB bytes, " + got.pair.length + " exact native bytes.");
}
