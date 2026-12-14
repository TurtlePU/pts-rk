#!/usr/bin/env bash
# Fresh recursive readback in the pinned Rocq environment (docs/DirectR-CI.md).
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd -P)
work=$(mktemp -d "${TMPDIR:-/tmp}/ptsrk-cumulative.XXXXXXXX")
work=$(cd "$work" && pwd -P)
pin=723cf2ec61c737ae82ba33d2e7db44f650122b0e
echo "Verification directory: $work"
mkdir "$work/pristine"
cd "$root"
git archive "$pin" dune-project theories | tar -xf - -C "$work/pristine"
(cd "$work/pristine" && dune build -j 2 --no-buffer theories/Ranks.vo) > "$work/pristine-build.log" 2>&1
units=(Rules Principal Checking RankView Normalization Heads Canonicity Low RankTest Separation
       ChurchIteration GrowthControl Observation Counts Arity Effects Polynomial RankLimits
       TwoSlots ExactRank Audit Spectrum Degree Redexes Rounds Scan FullAudit
       Branches Many ArityAudit)
targets=(); libraries=()
for unit in "${units[@]}"; do
    targets+=("theories/Cumulative/$unit.vo")
    libraries+=("PTSrk.Cumulative.$unit")
done
sources=(theories/Cumulative/*.v)
test "${#sources[@]}" = "${#units[@]}"
dune build -j 2 --no-buffer --build-dir "$work/build" "${targets[@]}" > "$work/build.log" 2>&1
reports=$(grep -h '^Print Assumptions ' "${sources[@]}" | wc -l)
original=$(grep -c '^Print Assumptions ' theories/Ranks.v)
actual=$(grep -c '^Closed under the global context$' "$work/build.log")
test "$actual" -eq "$((reports + original))"
echo "Found $actual closed reports including $((reports)) requested in the cumulative modules."
# Compare the full assumptions/unsafe-features footer. Both checks are recursive.
for kind in pristine cumulative; do
    if [[ $kind = pristine ]]; then
        modules=(PTSrk.Ranks)
        dir="$work/pristine/_build/default/theories"
    else
        modules=("${libraries[@]}")
        dir="$work/build/default/theories"
    fi
    rocq check -o -R "$dir" PTSrk "${modules[@]}" > "$work/$kind-kernel.log" 2>&1
    for library in "${modules[@]}"; do
        grep -Fxq "Checking library: $library" "$work/$kind-kernel.log"
    done
    sed -n '/^CONTEXT SUMMARY/,$p' "$work/$kind-kernel.log" > "$work/$kind-context"
    test -s "$work/$kind-context"
done
cmp "$work/pristine-context" "$work/cumulative-context"
python3 -B "$root/cumulative/test_checker.py"
echo 'Recursive kernel checks passed; the assumption inventories agree.'
