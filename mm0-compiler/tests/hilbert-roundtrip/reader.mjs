import assert from "node:assert/strict";
import {execFileSync} from "node:child_process";
import {mkdirSync,readFileSync,writeFileSync} from "node:fs";
import {join,resolve} from "node:path";
import {fileURLToPath} from "node:url";
import {readPackage} from "../../hilbert-reader/read.mjs";
import {verifySource} from "../../verification.mjs";
import {u0,u1} from "../target.mjs";

const [compiler,reader,dir] = process.argv.slice(2).map(p => resolve(p));
mkdirSync(dir);
const root = fileURLToPath(new URL("../../../",import.meta.url));
const base = readFileSync(join(root,"mm0-compiler/rocq/theories/CombinatoryLogic-rk/CombinatoryPTS-rk.mm0"));
const archived = member => readFileSync(join(root,"mm0-compiler/fixtures/roundtrip",member));
function assemble(folder,claim,proof,extra="") {
  const d = join(dir,folder);
  mkdirSync(d);
  const theory = Buffer.concat([base,Buffer.from(extra)]);
  const header = "theorem certified: $ " + claim + " $";
  const spec = Buffer.concat([theory,Buffer.from("\n" + header + ";\n")]);
  writeFileSync(join(d,"base.mm0"),theory);
  writeFileSync(join(d,"probe.mm0"),spec);
  writeFileSync(join(d,"probe.mm1"),'import "base.mm0";\npub ' + header + " = '" + proof + ";\n");
  execFileSync(process.env.MM0RS || "mm0-rs",["compile","--strip","-W","probe.mm1","probe.mmb"],{cwd:d});
  return {spec,binary:readFileSync(join(d,"probe.mmb")),d};
}
const run = (p,pin) => readPackage(compiler,reader,p.spec,p.binary,"certified",pin);
const U = "(u z)", U1 = "(u (s z))", judgment = (m,t) => "h " + m + " " + t;
const basic = assemble("universe",judgment(U,U),"(! h_universe $ z $)");
const via = assemble("via-reduction",judgment(U,U),
  "(! h_subject $ (u z) $ $ (u z) $ $ (u z) $ (! h_universe $ z $) (! rr $ (u z) $))");
assert.notDeepEqual(basic.binary,via.binary);
const other = assemble("other-universe",judgment(U1,U),"(! h_universe $ (s z) $)");
const pin = join(dir,"universe.pin");
writeFileSync(pin,Buffer.concat([u0,u0]));
for (const [p,expected] of [[basic,Buffer.concat([u0,u0])],[via,Buffer.concat([u0,u0])],
                            [other,Buffer.concat([u1,u0])]]) {
  const {pair,trace} = await run(p);
  assert.deepEqual(pair,expected);
  writeFileSync(join(p.d,"record.bin"),trace);
  writeFileSync(join(p.d,"readback.bin"),pair);
}
assert.deepEqual((await run(via,pin)).pair,readFileSync(pin));
await assert.rejects(run(other,pin),/ground Hilbert reader rejected/);
await assert.rejects(readPackage(compiler,reader,basic.spec,other.binary,"certified"),/MM0 rejected/);
await assert.rejects(readPackage(compiler,reader,basic.spec,basic.binary,"missing"),/selected ground theorem/);
console.log("Two independent proofs of U₀ : U₀ accepted. U₁ : U₀ accepted without a pin and refused at the U₀ pin. Crossed MMB and unknown name refused.");

// An actual valid MM0 extension derives an open native variable at depth zero.
// The reference profile must reject even a correctly authenticated extension.
const forged = assemble("extra-axiom",judgment("(v z)",U),"(! newassumption)",
                        "\naxiom newassumption: $ h (v z) (u z) $;\n");
verifySource(forged.spec,forged.binary,true);
await assert.rejects(run(forged),/selected ground theorem/);
console.log("Extended MM0 theory passed upstream verification and was refused by the fixed-theory reader.");

// Reuse the independently frozen MMBs, bypassing the forward producer.
for (const name of ["identity0","identity1","apply","redexDomain","specialize","crossing"]) {
  const spec = archived(name+"/probe.mm0"), mmb = archived(name+"/probe.mmb");
  if (name === "crossing") {
    verifySource(spec,mmb,true);
    await assert.rejects(readPackage(compiler,reader,spec,mmb,"probe"),/ground Hilbert reader rejected/);
    console.log("The verified open substitution judgment is outside the ground h endpoint.");
  } else {
    const {pair} = await readPackage(compiler,reader,spec,mmb,"probe");
    assert.deepEqual(pair,archived(name+"/original.bin"));
    console.log(name + " accepted with exact " + pair.length + "-byte pair.");
  }
}
