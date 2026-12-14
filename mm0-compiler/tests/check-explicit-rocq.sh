#!/usr/bin/env bash
# Independent XPR7 field oracles and pristine assumption audit.
set -euo pipefail
if (( $# < 1 || $# > 7 )); then echo "Usage: bash check-explicit-rocq.sh EXPLICIT_FIXTURES [CUT_FIXTURES [GROUND_CALL_FIXTURES [SYMBOLIC_FIXTURES [SCOPED_FIXTURES [CONVERSION_FIXTURES [RELEASE_FIXTURES]]]]]]" >&2; exit 2; fi
fixtures="$(cd "$1" && pwd -P)"
cuts="$(cd "${2:-$1}" && pwd -P)"
root="$(cd "$(dirname "$0")/../.." && pwd -P)"
pin="${DIRECT_R_LOCAL_HOME:-${XDG_DATA_HOME:-$HOME/.local/share}/pts-rk-ci}"
if [[ -d "$pin/opam" && -z "${OPAMROOT:-}${OPAMSWITCH:-}" ]]; then
  export OPAMROOT="$pin/opam" OPAMSWITCH="${DIRECT_R_LOCAL_SWITCH:-pts-rk-ci}"
fi
export PATH="$pin/bin:$PATH"
out="$(mktemp -d "${TMPDIR:-/tmp}/ptsrk-mm0-direct-rocq.XXXXXXXX")"
out="$(cd "$out" && pwd -P)"
echo "Verification logs: $out"
stage() {
  local name="$1" rc=0
  shift
  printf '%q ' "$@" > "$out/$name.command"; printf '\n' >> "$out/$name.command"
  date -u '+%FT%TZ' > "$out/$name.start"
  "$@" > "$out/$name.log" 2>&1 || rc=$?
  printf '%s\n' "$rc" > "$out/$name.exit"; date -u '+%FT%TZ' > "$out/$name.end"
  if ((rc)); then tail -35 "$out/$name.log"; return "$rc"; fi
  echo "$name passed"
}
cd "$root"
if [[ $# == 1 && ! -f "$cuts/cuts-255.xpr" ]]; then
  cuts="$out/cut-fixtures"
  stage cut-fixtures node mm0-compiler/tests/chain-cuts.mjs "$(dirname "$fixtures")" "$cuts" --all-chains
fi
if [[ $# -ge 3 ]]; then
  ground="$(cd "$3" && pwd -P)"
else
  ground="$out/ground-fixtures"
  stage ground-fixtures node mm0-compiler/tests/ground-calls.mjs "$(dirname "$fixtures")" "$ground"
fi
if [[ $# -ge 4 ]]; then
  symbolic="$(cd "$4" && pwd -P)"
else
  symbolic="$out/symbolic-fixtures"
  stage symbolic-fixtures node mm0-compiler/tests/symbolic.mjs "$(dirname "$fixtures")" "$symbolic"
fi
if [[ $# -ge 5 ]]; then
  scoped="$(cd "$5" && pwd -P)"
else
  scoped="$out/scoped-fixtures"
  stage scoped-fixtures node mm0-compiler/tests/scoped.mjs "$(dirname "$fixtures")" "$scoped"
fi
if [[ $# -ge 6 ]]; then
  conversion="$(cd "$6" && pwd -P)"
else
  conversion="$out/conversion-fixtures"
  stage conversion-fixtures node mm0-compiler/tests/conversion.mjs "$(dirname "$fixtures")" "$conversion"
fi
if [[ $# -ge 7 ]]; then
  release="$(cd "$7" && pwd -P)"
else
  release="$out/release-fixtures"
  stage release-fixtures node mm0-compiler/tests/release-cost.mjs "$(dirname "$fixtures")" "$release"
fi
stage versions opam list --installed --short --columns=name,version rocq-core ocaml-base-compiler dune rocq-equations rocq-stdlib
pristine=723cf2ec61c737ae82ba33d2e7db44f650122b0e
stage archive git archive --format=tar -o "$out/upstream.tar" "$pristine" dune-project theories
mkdir "$out/upstream" "$out/project" "$out/oracle"
stage unpack tar -xf "$out/upstream.tar" -C "$out/upstream"
# Compile the release sources in isolation from the upstream kernel.
proof_root="$root/mm0-compiler/rocq"
cd "$proof_root"
cp dune-project "$out/project/"
for dir in theories theories/mm0_compiler theories/mm0_compiler/inhabitation theories/mm0_compiler/binary theories/mm0_compiler/reader theories/ExplicitPTS theories/mm0_compiler/explicit theories/NormalizationComplexity \
    theories/CombinatoryLogic-rk theories/Interpretation_of_R; do
  mkdir -p "$out/project/$dir"
  cp "$dir/dune" "$dir/"*.v "$out/project/$dir/"
done
build=(opam exec -- dune build -j "${DIRECT_R_JOBS:-2}" --cache=disabled --display=short --no-buffer)
kernel=(opam exec -- rocq check -bytecode-compiler yes -o)
stage upstream-build "${build[@]}" --root "$out/upstream" --build-dir "$out/baseline" theories/Ranks.vo
stage upstream-kernel "${kernel[@]}" -Q "$out/baseline/default/theories" PTSrk PTSrk.Ranks
stage build "${build[@]}" --root "$out/project" --build-dir "$out/build" \
  theories/mm0_compiler/explicit/{Origin,GroundSize,ChainInterface,Tagged,ChainCutGap,ChainCutTelescope,GroundCalls,GroundCallWire,Symbolic,SymbolicWire,ScopeMasks,Scoped,ScopedAlpha,ScopedWire,Conversion,ConversionMachine,ConversionReplay,ConversionWire,Mixed,PhysicalRelease,ReleaseMeaning,ReplayWork,StockRelease,StockPlan,StockRecords,WordPlan,Release,FileWork,PublicRead,ByteRelease,MMBRead,StockDispatch,ReleaseStep,DispatchIO,PublicFrames,ArenaChecks,MatchDag,StockStore,MacroInstance,OperatorTable,SchemaRead,HashArena,CallFrame,GateReplay,PortEvidence,PublicScope}.vo
trees="$out/build/default/theories"
flags=(-Q "$trees" PTSrk -Q "$trees/mm0_compiler" PTSrk.MM0Compiler
       -Q "$trees/mm0_compiler/inhabitation" PTSrk.MM0Compiler.Inhabitation
       -Q "$trees/mm0_compiler/binary" PTSrk.MM0Compiler.Binary
       -Q "$trees/Interpretation_of_R" Interpretation_of_R
       -Q "$trees/mm0_compiler/explicit" PTSrk.MM0Compiler.Explicit
       -Q "$trees/CombinatoryLogic-rk" PTSrk.Combinatory)
stage kernel "${kernel[@]}" "${flags[@]}" PTSrk.MM0Compiler.Explicit.{Origin,GroundSize,ChainInterface,Tagged,ChainCutGap,ChainCutTelescope,GroundCalls,GroundCallWire,Symbolic,SymbolicWire,ScopeMasks,Scoped,ScopedAlpha,ScopedWire,Conversion,ConversionMachine,ConversionReplay,ConversionWire,Mixed,PhysicalRelease,ReleaseMeaning,ReplayWork,StockRelease,StockPlan,StockRecords,WordPlan,Release,FileWork,PublicRead,ByteRelease,MMBRead,StockDispatch,ReleaseStep,DispatchIO,PublicFrames,ArenaChecks,MatchDag,StockStore,MacroInstance,OperatorTable,SchemaRead,HashArena,CallFrame,GateReplay,PortEvidence,PublicScope}
for x in upstream-kernel kernel; do
  sed -n '/^CONTEXT SUMMARY/,$p' "$out/$x.log" > "$out/$x.context"
  test -s "$out/$x.context"
done
stage assumptions diff -u "$out/upstream-kernel.context" "$out/kernel.context"
python3 - "$proof_root" "$out" <<'PYREPORT'
from pathlib import Path
import re, sys
root, out = map(Path, sys.argv[1:])
report = []
for path in sorted((root / 'theories/mm0_compiler/explicit').glob('*.v')):
    mod = 'PTSrk.MM0Compiler.Explicit.' + path.stem
    report.append('Require ' + mod + '.')
    report.extend('Print Assumptions ' + mod + '.' + n + '.' for n in
                  re.findall(r'^Print Assumptions (\w+)\.$',path.read_text(),re.M))
(out / 'Report.v').write_text('\n'.join(report)+'\n')
PYREPORT
stage report opam exec -- rocq compile -q -w -overriding-logical-loadpath "${flags[@]}" "$out/Report.v"
stage coverage python3 - "$proof_root" "$out" <<'PY'
from pathlib import Path
import hashlib, re, sys
root, out = map(Path, sys.argv[1:])
log = (out / 'kernel.log').read_text()
reports = 0
for path in sorted((root / 'theories/mm0_compiler/explicit').glob('*.v')):
    assert path.read_bytes() == (out/'build/default'/path.relative_to(root)).read_bytes()
    prefix = 'PTSrk.MM0Compiler.Explicit.' + path.stem
    assert 'Checking library: ' + prefix + '\n' in log
    print(hashlib.sha256(path.read_bytes()).hexdigest(), path.name)
    for name in re.findall(r'^Print Assumptions (\w+)\.$',path.read_text(),re.M):
        assert 'checking cst:' + prefix + '.' + name + '\n' in log
        reports += 1
closed = lambda name: (out/(name+'.log')).read_text().count('Closed under the global context')
assert reports and closed('report') == reports
print(reports,'closed declarations;',log.count('Checking library:'),'libraries checked')
PY
cd "$out/oracle"
cat > Extract.v <<'ROCQ'
From Stdlib Require Import List PeanoNat Extraction ExtrOcamlBasic ExtrOcamlNatInt.
From PTSrk.MM0Compiler.Explicit Require Import Wire Chain ChainInterface Tagged ChainCuts GroundCallWire GroundCalls.
From PTSrk.MM0Compiler.Explicit Require SymbolicWire ScopeMasks ScopedWire ConversionWire ConversionMachine PhysicalRelease StockPlan PublicRead.
(* ChainCuts.none and the option constructor both capitalize to None in OCaml. *)
Extract Inductive option => "option" [ "Stdlib.Option.Some" "Stdlib.Option.None" ].
Set Extraction Output Directory ".".
Definition cut_wire := ChainCuts.payload.
Import GroundCallWire.
Definition diamond_line a b c d e lv lo l op_l r op_r join op_j tail op_tail inner outer :=
  let v := cite 1 0 in let g := cite 5 in
  let left := operand op_l b c (g l) v in let right := operand op_r b d (g r) v in
  let both := operand op_tail d e (operand op_j c tail (g join) left) right in
  let body := saved b e both (operand lo a b (g lv) v) in
  write (proof (binder a inner (outer+1) (binder a e (inner+1) body)) outer).
Import List.ListNotations.
Definition alias_rows k :=
  let decl:=ConversionWire.op_row 5 [] 0 None in
  ConversionWire.sort_row 6::decl::List.map (fun i=>ConversionWire.op_row 5 (List.repeat 0 (k-i mod 3)) 0 None) (List.seq 0 k).
Definition alias_requests k table :=
  let r:=ConversionWire.assertion 6 [] [49;54;50] (Some ([],ConversionWire.Gate false false 0 0 None)) in
  let rows:=alias_rows k++[r] in
  let pool:=negb (SymbolicWire.total ConversionWire.D rows<=?PhysicalRelease.physical table rows) in
  let numbers:=if pool then [76;0;List.length table]++table++List.map PhysicalRelease.kind rows++[3]
    else [75;0]++List.flat_map ConversionWire.fields (alias_rows k)++[6;0;3;49;54;50;3] in
  List.map StockPlan.field (numbers++[17;22;82])++[StockPlan.compare false 0 0;StockPlan.compare false 0 0].
Lemma alias_ok k t : List.Forall StockPlan.compatible (alias_requests k t).
Proof. unfold alias_requests;apply List.Forall_app;split;[apply List.Forall_map,List.Forall_forall;intros;exact I|repeat constructor]. Qed.
Definition alias_file k t := ConversionWire.payload (StockPlan.stream (StockPlan.compile _ (alias_ok k t))).
Definition manifest xs:=match PublicRead.read xs with
 |Some (k,t,ds)=>[k;(match t with Some bs=>List.length bs|None=>0 end);List.length ds;
                     List.fold_right (fun d n=>List.length (snd d)+n) 0 ds]
 |None=>[] end.
Extraction "oracle.ml" Wire.payload Chain.public_fields Chain.file_bytes Tagged.chain_payload
  ChainInterface.original_fields ChainInterface.original_subject ChainCuts.straight_payload cut_wire GroundCallWire.wide GroundCalls.check_plan diamond_line SymbolicWire.doubling
  ScopedWire.dummy_file ScopedWire.nested_file ScopeMasks.members ScopeMasks.accepts
  ConversionWire.fixture ConversionMachine.control alias_file PhysicalRelease.shift_work manifest.
ROCQ
stage extract opam exec -- rocq compile -q -w -overriding-logical-loadpath "${flags[@]}" Extract.v
cat > main.ml <<'OCAML'
let print = List.iter (function
  | Oracle.Tag n -> Printf.printf "t%d\n" n
  | Oracle.Number n -> Printf.printf "n%d\n" n)
let rec binary n =
  if n = 1 then Oracle.One else Oracle.Digit (n mod 2 = 1, binary (n / 2))
let split c s = if s = "" then [] else String.split_on_char c s
let ns s = List.map int_of_string (split ',' s)
let () =
  let k = int_of_string Sys.argv.(1) in
  if Array.length Sys.argv = 2 then print (Oracle.payload k) else
  if Sys.argv.(2) = "manifest" then List.iter (Printf.printf "%d\n") (Oracle.manifest (ns Sys.argv.(3))) else
  if Sys.argv.(2) = "alias" then print (Oracle.alias_file k (ns Sys.argv.(3))) else
  if Sys.argv.(2) = "shift" then Printf.printf "%d\n" (Oracle.shift_work k 0 k) else
  if Sys.argv.(2) = "conversion" then print (Oracle.fixture k (int_of_string Sys.argv.(3)) (ns Sys.argv.(4))) else
  if Sys.argv.(2) = "replay" then Printf.printf "%b\n" (Oracle.control (ns Sys.argv.(3))) else
  if Sys.argv.(2) = "dummy" then print Oracle.dummy_file else
  if Sys.argv.(2) = "nested" then print (Oracle.nested_file k) else
  if Sys.argv.(2) = "masks" then (
    let operand s = match split ':' s with
      | ["a";a] -> Oracle.Atom0 (int_of_string a)
      | ["r";m;v] -> Oracle.Regular (Oracle.members (ns m), Oracle.members (ns v))
      | _ -> failwith "scope operand" in
    let input = open_in Sys.argv.(3) in
    let rec compare n = match input_line input with
      | line -> (match split ' ' line with
        | [want;args] when (Oracle.accepts (List.map operand (split ';' args))) = bool_of_string want
          -> compare (n+1)
        | _ -> failwith ("scope mismatch: " ^ line))
      | exception End_of_file -> close_in input; Printf.printf "%d\n" n in compare 0) else
  if Sys.argv.(2) = "symbolic" then print (Oracle.doubling k) else
  if Sys.argv.(2) = "wide" then print (Oracle.wide k (int_of_string Sys.argv.(3))) else
  if Sys.argv.(2) = "diamond" then (match ns Sys.argv.(3) with
    | [a;b;c;d;e;lv;lo;l;ol;r;orr;j;oj;t;ot;i;o] ->
      print (Oracle.diamond_line a b c d e lv lo l ol r orr j oj t ot i o)
    | _ -> failwith "diamond public slots") else
  if Sys.argv.(2) = "plan" then (
    let laws = Array.of_list (List.map (fun x -> match ns x with b::hs -> Some (hs,b)
       | [] -> None) (split ';' Sys.argv.(3))) in
    let p = List.rev_map (fun x -> match ns x with [a;tag;i] ->
      a,(if tag=0 then Oracle.Hypothesis i else Oracle.Axiom_at i) | _ -> failwith "reason")
      (split ';' Sys.argv.(5)) in
    let fetch i = if i < Array.length laws then laws.(i) else None in
    Printf.printf "%b %b\n" (Oracle.check_plan fetch (ns Sys.argv.(4)) p) (List.mem_assoc k p)) else
  if Sys.argv.(2) = "cuts" then print (Oracle.straight_payload k) else
  if Sys.argv.(2) = "choices" then (
    let three a b c = Oracle.Extra (Oracle.Extra (Oracle.First a,b),c) in
    let path = Oracle.Edge (Oracle.Seed (2,three 1 3 5),0,three 0 2 4) in
    let slot a = if a=2 then k else int_of_string Sys.argv.(3) in
    print (Oracle.cut_wire 7 path slot)) else
  if Sys.argv.(2) = "tagged" then print (Oracle.chain_payload k) else
  if Sys.argv.(2) = "original" then print (Oracle.original_fields k) else
  if Sys.argv.(2) = "subject" then print (Oracle.original_subject k) else
  let b = if k = 0 then None else Some (binary k) in
  Printf.printf "%d\n" (Oracle.file_bytes b); print (Oracle.public_fields b)
OCAML
stage link opam exec -- ocamlopt -w -3 -o oracle oracle.mli oracle.ml main.ml
cp "$root/mm0-compiler/tests/byte-oracle.v.in" ByteOracle.v
cp "$root/mm0-compiler/tests/byte-oracle.ml" byte_driver.ml
stage byte-extract opam exec -- rocq compile -q -w -overriding-logical-loadpath "${flags[@]}" ByteOracle.v
stage byte-link opam exec -- ocamlfind ocamlopt -w -a -package zarith -linkpkg byte_oracle.mli byte_oracle.ml byte_driver.ml -o byte-oracle
stage byte-compare node "$root/mm0-compiler/tests/release-bytes.mjs" "$(dirname "$fixtures")" "$out/bytes" "$out/oracle/byte-oracle" "$release"
stage compare node --input-type=module - "$root" "$fixtures" "$out" "$cuts" "$ground" "$symbolic" "$scoped" "$conversion" "$release" <<'JS'
import assert from "node:assert/strict";
import {execFileSync} from "node:child_process";
import {readFileSync,readdirSync} from "node:fs";
import {pathToFileURL} from "node:url";
const [root,fixtures,out,cuts,ground,symbolic,scoped,conversion,release]=process.argv.slice(2);
const {encodeNat,readNat}=await import(pathToFileURL(root+"/mm0-compiler/nat.mjs"));
const {layout}=await import(pathToFileURL(root+"/mm0-compiler/explicit/xpr.mjs"));
const {kernel,run}=await import(pathToFileURL(root+"/explicit/tools/run.mjs"));
const oracle=(...args) => execFileSync(out+"/oracle/oracle",args,{encoding:"utf8"}).trim().split("\n");
const encode=fields => Buffer.concat(fields.map(s =>
  s[0]==="t" ? Buffer.of(Number(s.slice(1))) : encodeNat(BigInt(s.slice(1)))));
const header=Buffer.from("Explicit PTSrk Proof Certificate v7\n");
// Read physical MMB command lengths directly; the oracle supplies every
// other byte, including declarations, classifiers and the transport schedule.
function lastWords(bytes) {
  function instruction(at) {
    const n=[0,1,2,4][bytes[at]>>>6];
    return {op:bytes[at]&63,arg:n?bytes.readUIntLE(at+1,n):0,next:at+1+n};
  }
  let at=bytes.readUInt32LE(24), row;
  while (bytes[at]) {row=instruction(at); assert.ok(row.arg>0); at+=row.arg;}
  assert.equal(row.op,6);
  const words=[];
  for(let i=row.next;i<at;) {
    const {op,arg,next}=instruction(i); i=next;
    if(!op){assert.equal(i,at);break;}
    words.push(64*arg+op);
  }
  return words;
}
for(const d of [0,2,5]) for(const b of [0,2,7]) for(const r of [1,2,8]) {
  const name=conversion+"/d"+d+"-b"+b+"-r"+r;
  const words=lastWords(readFileSync(name+".mmb"));
  assert.deepEqual(Buffer.concat([header,encode(oracle(String(d),"conversion",String(r),words.join(",")))]),
      readFileSync(name+".xpr"), name);
}
for(const k of [16,32,64,96]) {
  const b=readFileSync(release+"/aliases-"+k+".mmb"),tab=b.subarray(0,b.readUInt32LE(24));
  assert.deepEqual(Buffer.concat([header,encode(oracle(String(k),"alias",tab.join(",")))]),
    readFileSync(release+"/aliases-"+k+".xpr"));
}
for(const row of JSON.parse(readFileSync(release+"/costs.json")).filter(r=>r.name.startsWith("shift-"))) {
  const k=row.name.slice(6);assert.equal(Number(oracle(k,"shift")[0]),row.scans.unfoldNodes);
}
for(const trial of JSON.parse(readFileSync(release+"/costs.json"))) {
  const b=readFileSync(release+"/"+trial.name+".xpr"),xs=[];
  for(const e of layout(b)) if(b[e.start]===0) {
    const [n,end]=readNat(b,e.start+1);if(end+3===e.end && b[end]===8) xs.push(Number(n));
  }
  const input=readFileSync(release+"/"+trial.name+".mmb");
  const count=input[5]+input.readUInt32LE(8)+input.readUInt32LE(12);
  assert.deepEqual(oracle("0","manifest",xs.join(",")).map(Number),[xs[1],trial.pooled?xs[2]:0,count,trial.P]);
  assert.equal(oracle("0","manifest",[...xs,6].join(","))[0],"");
}
console.log("The extracted reader recovered the selected ordinal, directory and all proof lengths in ten files; every trailing truncated row was rejected.");
console.log("Four complete ordinary and pooled alias files matched the extracted typed planner; all five unfolding counts matched.");
const replay=xs=>oracle("0","replay",xs.join(","))[0];
const proof=[2,4,3,0,5,7];
for(const xs of [proof,[1,1,...proof],[2,4,3,0,6,5,8],[2,3,0,3,0]]) assert.equal(replay(xs),"true");
const bad=[[],[...proof].reverse(),[2,4,5,7],[2,4,3,0,5,1,7],[2,4,3,0,5,8],
  ...proof.map((_,i)=>proof.filter((v,j)=>j!==i))];
for(const xs of bad) assert.equal(replay(xs),"false",xs.join(","));
console.log("27 complete conversion files matched extraction; 4 valid and",bad.length,"invalid guarded replay schedules agreed.");
for (const k of [0,1,2,4,8])
  assert.deepEqual(readFileSync(scoped+"/nested-"+k+".xpr"),
    Buffer.concat([header,encode(oracle(String(k),"nested"))]));
assert.deepEqual(readFileSync(scoped+"/dummy.xpr"),Buffer.concat([header,encode(oracle("0","dummy"))]));
const maskCount=readFileSync(scoped+"/masks.txt","utf8").trim().split("\n").length;
assert.equal(Number(oracle("0","masks",scoped+"/masks.txt")[0]),maskCount);
console.log("Six complete scoped files matched extraction;",maskCount,"dependency and freshness cases agreed.");
for (const k of [0,1,2,4,8,12])
  assert.deepEqual(readFileSync(symbolic+"/doubling-"+k+".xpr"),
    Buffer.concat([header,encode(oracle(String(k),"symbolic"))]));
console.log("Six complete symbolic certificates agree byte for byte with the extracted oracle.");

for (const k of [0,1,2,4,8,12]) {
  const bytes=Buffer.concat([header,encode(oracle(String(k)))]);
  assert.deepEqual(bytes,readFileSync(fixtures+"/doubling-"+k+".xpr"));
  console.log(k,bytes.length,"matching bytes");
}
const cases = readdirSync(fixtures).filter(f => /^chain-\d+\.xpr$/.test(f));
assert.ok(cases.includes("chain-64.xpr") && cases.includes("chain-255.xpr"));
for (const name of cases) {
  const atoms = Number(name.match(/\d+/)[0]);
  const k=String(atoms-1), [size,...fields]=oracle(k,"chain");
  const bytes=readFileSync(fixtures+"/"+name), last=layout(bytes).at(-1);
  assert.equal(bytes.length,Number(size));
  assert.deepEqual(bytes.subarray(last.classifier,last.end),encode(fields));
  assert.deepEqual(readFileSync(fixtures+"/tagged-"+atoms+".xpr"),Buffer.concat([header,encode(oracle(k,"tagged"))]));
  assert.deepEqual(readFileSync(fixtures+"/model-"+atoms+".raw"),encode(oracle(k,"original")));
}
console.log(cases.length,"lengths matched both public classifiers, the iterator byte count and the complete tagged file");
for (const k of [1,2,4,8,16,32,64,128]) for (const r of [1,4,16]) {
  const actual=readFileSync(ground+"/wide-"+k+"-"+r+".xpr");
  assert.deepEqual(Buffer.concat([header,encode(oracle(String(k),"wide",String(r)))]),actual);
}
for (const name of ["open","closed"]) {
  const base=ground+"/diamond-"+name, bytes=readFileSync(base+".xpr"), row=layout(bytes).at(-2);
  assert.deepEqual(encode(oracle("0","diamond",readFileSync(base+".slots","utf8"))),
                   bytes.subarray(row.start,row.end));
}
const plans=JSON.parse(readFileSync(ground+"/plans.json","utf8"));
const csv=lines=>lines.map(xs=>xs.join(",")).join(";");
for (const {rules,hyps,goal,plan} of plans) {
  const check=p=>oracle(String(goal),"plan",csv(rules),hyps.join(","),csv(p))[0];
  assert.equal(check(plan),"true "+plan.some(([a])=>a===goal));
  assert.equal(check([[goal,0,hyps.length]]),"false true");
  if (rules.length===2 && rules[1].join(",")==="1,1" && goal===1)
    assert.equal(check([[1,1,1]]),"false true");
}
console.log("24 complete wide certificates and both private diamond proofs matched extraction; checked",plans.length,"public plans and forged hypotheses.");
for (let atoms=1; atoms<=255; ++atoms) {
  assert.deepEqual(readFileSync(cuts+"/cuts-"+atoms+".xpr"),Buffer.concat([header,encode(oracle(String(atoms-1),"cuts"))]));
}
for (const [seed,edge,name] of [[1,0,"s0"],[3,4,"s1"],[5,2,"s2"]]) {
  assert.deepEqual(readFileSync(cuts+"/choices-"+name+".xpr"),Buffer.concat([header,encode(oracle(String(seed),"choices",String(edge)))]));
}
console.log("All 255 chain-cut files and three independent duplicate-slot choices matched in full.");
const elaborator=await kernel("elaborator"), checker=await kernel("checker");
for (const atoms of [1,8,16,32,64]) {
  const k=String(atoms-1), pair=Buffer.concat([encode(oracle(k,"subject")),encode(oracle(k,"original"))]);
  const elaborated=run(elaborator,"elaborate",pair);
  run(checker,"check",elaborated);
  assert.deepEqual(elaborated,readFileSync(fixtures+"/original-"+atoms+".xpr"));
  console.log(atoms,"atoms:",elaborated.length,"original-model proof bytes matched stock elaboration of the Rocq witness");
}
JS
cat "$out/coverage.log" "$out/byte-compare.log" "$out/compare.log"
