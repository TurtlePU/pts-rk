#!/usr/bin/env bash
# Compile exactly the files extracted from the paper.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd -P)
out=$(mktemp -d "${TMPDIR:-/tmp}/hilbert-check.XXXXXX")
out=$(cd "$out" && pwd -P)
printf 'Build directory %s\n' "$out"
python3 "$here/tangle.py" --check
python3 "$here/tangle.py" --out "$out"
cd "$out"
rustc --edition=2021 -Dwarnings --crate-type lib hilbert.rs -o libhilbert.rlib
link=(--edition=2021 -Dwarnings --extern "hilbert=$out/libhilbert.rlib")
rustdoc "${link[@]}" --test hilbert.rs
rustc "${link[@]}" --test verify.rs -o tests
./tests
rustc "${link[@]}" verify.rs -o emit
./emit > HilbertExamples.v
if [[ -n "${HILBERT_ROCQ_THEORIES:-}" ]]; then
    lib=$HILBERT_ROCQ_THEORIES
    "${ROCQ:-rocq}" compile -q -Q "$lib" PTSrk \
        -Q "$lib/CombinatoryLogic-rk" PTSrk.Combinatory \
        -Q "$lib/Interpretation_of_R" Interpretation_of_R \
        -Q "$lib/NormalizationComplexity" PTSrk.NormalizationComplexity HilbertExamples.v
    printf 'Rocq checked %s subject/type pairs.\n' "$(grep -c '^Goal ' HilbertExamples.v)"
else
    printf 'Emitted %s Rocq comparisons in %s/HilbertExamples.v\n' \
        "$(grep -c '^Goal ' HilbertExamples.v)" "$out"
fi
