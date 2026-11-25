#!/usr/bin/env bash
set -euo pipefail
export PATH="/Users/akuklev/.local/share/pts-rk-ci/bin:$PATH"
export OPAMROOT=/Users/akuklev/.local/share/pts-rk-ci/opam
export OPAMSWITCH=pts-rk-ci
audit_root=/Users/akuklev/air/pts-rk
audit_log=/tmp/pts-rk-low-validity-acceptance-20261030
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
  python3 "$audit_log/prepare.py"
  mkdir -p "$audit_pristine"
  git archive --output="$audit_log/pristine.tar" 723cf2ec61c737ae82ba33d2e7db44f650122b0e
  tar -xf "$audit_log/pristine.tar" -C "$audit_pristine"
  opam exec -- rocq -v > "$audit_log/versions.log"
  opam exec -- dune --version >> "$audit_log/versions.log"
  opam exec -- ocamlc -version >> "$audit_log/versions.log"
  ;;
 build)
  run fresh opam exec -- timeout 1200 dune build --root "$audit_snapshot" --build-dir "$audit_build" --display=short --no-buffer -j 2 low_validity_audit/LowValidityAudit.vo
  ;;
 kernel)
  run kernel opam exec -- timeout 1200 rocq check -silent -o -bytecode-compiler yes \
    -Q "$audit_build/default/theories" PTSrk \
    -Q "$audit_build/default/theories/NormalizationComplexity" PTSrk.NormalizationComplexity \
    -Q "$audit_build/default/theories/CombinatoryLogic-rk" PTSrk.Combinatory \
    -Q "$audit_build/default/theories/self_consistency" PTSrk.SelfConsistency \
    -Q "$audit_build/default/theories/Interpretation_of_R" Interpretation_of_R \
    -Q "$audit_build/default/low_validity_audit" PTSrk.LowValidityVerification \
    PTSrk.LowValidityVerification.LowValidityAudit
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
  python3 "$audit_log/final.py"
  ;;
esac
