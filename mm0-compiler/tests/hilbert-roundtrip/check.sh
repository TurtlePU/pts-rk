#!/usr/bin/env bash
set -euo pipefail
if [[ $# != 1 ]]; then echo 'Usage: bash check.sh COMPILER_BUILD_DIRECTORY' >&2; exit 2; fi
build=$(cd "$1" && pwd -P)
here=$(cd "$(dirname "$0")" && pwd -P)
root=$(cd "$here/../../.." && pwd -P)
out=$(mktemp -d "${TMPDIR:-/tmp}/ptsrk-hilbert-pilot.XXXXXX")
out=$(cd "$out" && pwd -P)
echo "Pilot evidence: $out"
export PTSRK_DEV_BUILD_DIR="$out/dune"
cd "$root/mm0-compiler/rocq"
dune build --root . --build-dir "$PTSRK_DEV_BUILD_DIR" theories/mm0_compiler/pilot/Forward.vo > "$out/build.log" 2>&1 || { tail -30 "$out/build.log"; exit 1; }
base="$out/dune/default/theories"
flags=(-Q "$base" PTSrk -Q "$base/CombinatoryLogic-rk" PTSrk.Combinatory
       -Q "$base/mm0_compiler/pilot" PTSrk.MM0Compiler.Pilot)
cd "$out"
cat > Extract.v <<'EOF'
From Stdlib Require Import Extraction ExtrOcamlBasic ExtrOcamlNatInt.
From PTSrk.MM0Compiler.Pilot Require Import Forward.
From PTSrk.Combinatory Require Import MM0FiniteAxioms.
Set Extraction Output Directory ".".
Extraction "pilot.ml" from_wire_trees cut MM0FiniteAxioms.all_axioms.
EOF
rocq compile -q -w -overriding-logical-loadpath "${flags[@]}" Extract.v > extract.log 2>&1
cp "$here/driver.ml" .
cp "$here/../../hilbert-reader/native_nat.ml" .
ocamlopt -o produce pilot.mli pilot.ml native_nat.ml driver.ml
"${KOTLINC:-kotlinc}" -Werror -cp "$build/compiler.jar" "$here/Readback.kt" -d readback.jar
node "$here/test.mjs" "$build" "$out" | tee tests.log
