#!/usr/bin/env bash
set -euo pipefail
export PATH="/Users/akuklev/.local/share/pts-rk-ci/bin:$PATH"
export OPAMROOT=/Users/akuklev/.local/share/pts-rk-ci/opam
export OPAMSWITCH=pts-rk-ci
audit_root=/Users/akuklev/air/pts-rk
audit_log=/var/folders/86/vq498k095wq19vvrcqm4c_s80000gq/T/pts-rk-hilbert-final-evidence-me7z_iz9
audit_snapshot="$audit_log/snapshot"
audit_build="$audit_log/fresh-build"
audit_pristine="$audit_log/pristine"
cd "$audit_root"
run() {
 local stage=$1 result
 shift
 date -u '+%Y-%m-%dT%H:%M:%SZ' > "$audit_log/$stage.start"
 printf '%q ' "$@" > "$audit_log/$stage.command"
 printf '\n' >> "$audit_log/$stage.command"
 set +e
 "$@" > "$audit_log/$stage.log" 2>&1
 result=$?
 set -e
 date -u '+%Y-%m-%dT%H:%M:%SZ' > "$audit_log/$stage.end"
 printf '%s\n' "$result" > "$audit_log/$stage.exit"
 printf '%s: exit %s\n' "$stage" "$result"
 if [[ $result != 0 ]]; then tail -60 "$audit_log/$stage.log"; return "$result"; fi
}
case $1 in
 prepare)
  mkdir -p "$audit_snapshot" "$audit_pristine"
  python3 - "$audit_snapshot" "$audit_log" <<'PY'
from pathlib import Path
import shutil,sys,hashlib,re,subprocess
out,log=map(Path,sys.argv[1:])
fs=[Path('dune-project')]+list(Path('theories').rglob('*.v'))+list(Path('theories').rglob('dune'))
for f in fs:
 dest=out/f;dest.parent.mkdir(parents=True,exist_ok=True);shutil.copy2(f,dest)
(log/'snapshot.sha256').write_text(''.join(hashlib.sha256(f.read_bytes()).hexdigest()+'  '+str(f)+'\n' for f in fs))
(log/'head.before').write_bytes(subprocess.check_output(['git','rev-parse','HEAD']))
(log/'cached.before.sha256').write_text(hashlib.sha256(subprocess.check_output(['git','diff','--cached','--binary'])).hexdigest()+'\n')
audit=out/'generation_audit';audit.mkdir()
(audit/'dune').write_text('(rocq.theory (name PTSrk.HilbertGenerationVerification) (package pts-rk) (modules HilbertGenerationAudit) (theories Stdlib Equations PTSrk PTSrk.Combinatory))\n')
lines=['From PTSrk.Combinatory Require Import HilbertApplicativeTyping HilbertMeasured HilbertDomainPrograms HilbertConstantFamilies CatalogueFreshening.']
coverage=[]
for module in ['HilbertApplicativeTyping', 'HilbertMeasured', 'HilbertDomainPrograms', 'HilbertConstantFamilies', 'CatalogueFreshening']:
 source=(Path('theories/CombinatoryLogic-rk')/(module+'.v')).read_text()
 for name in re.findall(r'^(?:Definition|Fixpoint|Lemma|Theorem|Inductive|Record) (\w+)\b',source,re.M):
  full=module+'.'+name;coverage.append(full);lines+=['Check '+full+'.','Print Assumptions '+full+'.']
lines += [Path('/tmp/pts-rk-literal-catalogue/LiteralCatalogueAgreement.v').read_text()]
(audit/'HilbertGenerationAudit.v').write_text('\n'.join(lines)+'\n')
(log/'coverage.txt').write_text('\n'.join(coverage)+'\n')
print('Exhaustive top-level public declarations:',len(coverage))
PY
  git archive --output="$audit_log/pristine.tar" 723cf2ec61c737ae82ba33d2e7db44f650122b0e
  tar -xf "$audit_log/pristine.tar" -C "$audit_pristine"
  opam exec -- rocq -v > "$audit_log/versions.log"
  opam exec -- dune --version >> "$audit_log/versions.log"
  opam exec -- ocamlc -version >> "$audit_log/versions.log"
  ;;
 build)
  run fresh opam exec -- timeout 1200 dune build --root "$audit_snapshot" --build-dir "$audit_build" --display=short --no-buffer -j 2 generation_audit/HilbertGenerationAudit.vo
  ;;
 kernel)
  run kernel opam exec -- timeout 1200 rocq check -silent -o -bytecode-compiler yes \
    -Q "$audit_build/default/theories" PTSrk \
    -Q "$audit_build/default/theories/NormalizationComplexity" PTSrk.NormalizationComplexity \
    -Q "$audit_build/default/theories/CombinatoryLogic-rk" PTSrk.Combinatory \
    -Q "$audit_build/default/theories/Interpretation_of_R" Interpretation_of_R \
    -Q "$audit_build/default/generation_audit" PTSrk.HilbertGenerationVerification \
    PTSrk.HilbertGenerationVerification.HilbertGenerationAudit
  ;;
 pristine)
  run pristine-build opam exec -- timeout 600 dune build --root "$audit_pristine" --display=short --no-buffer -j 2 theories/Ranks.vo
  run pristine-kernel opam exec -- timeout 600 rocq check -silent -o -bytecode-compiler yes \
    -Q "$audit_pristine/_build/default/theories" PTSrk PTSrk.Ranks
  ;;
 final)
  awk '/^CONTEXT SUMMARY$/ {p=1} p' "$audit_log/pristine-kernel.log" > "$audit_log/pristine-inventory.txt"
  awk '/^CONTEXT SUMMARY$/ {p=1} p' "$audit_log/kernel.log" > "$audit_log/inventory.txt"
  test "$(rg -c '^CONTEXT SUMMARY$' "$audit_log/kernel.log")" = 1
  test "$(rg -c '^CONTEXT SUMMARY$' "$audit_log/pristine-kernel.log")" = 1
  cmp "$audit_log/pristine-inventory.txt" "$audit_log/inventory.txt"
  python3 - "$audit_log" <<'PY'
from pathlib import Path
import sys,hashlib,subprocess
p=Path(sys.argv[1]);root=Path.cwd()
assert subprocess.check_output(['git','rev-parse','HEAD'])==(p/'head.before').read_bytes()
assert hashlib.sha256(subprocess.check_output(['git','diff','--cached','--binary'])).hexdigest()==(p/'cached.before.sha256').read_text().strip()
# Audit full dependency closure: every compiled project theory matches live bytes.
build=p/'fresh-build/default';n=0
for obj in build.rglob('*.vo'):
 source=obj.with_suffix('.v');relative=source.relative_to(build)
 if str(relative).startswith('generation_audit/'):continue
 assert source.read_bytes()==(root/relative).read_bytes(),relative
 n+=1
print('PASS: every source of',n,'compiled project objects equals live; HEAD/cached unchanged')
log=(p/'fresh.log').read_text();assert '\nAxioms:' not in log and '\nAssumptions:' not in log
print('Fresh closed reports:',log.count('Closed under the global context'))
print('Coverage:',len((p/'coverage.txt').read_text().splitlines()),'public top-level declarations')
PY
  git diff --check -- theories/CombinatoryLogic-rk
  ;;
esac
