#!/usr/bin/env bash
set -euo pipefail
if [[ $# != 1 ]]; then echo "Usage: bash check-forward.sh COMPILER_BUILD" >&2; exit 2; fi
compiler=$(cd "$1" && pwd -P)
here=$(cd "$(dirname "$0")" && pwd -P)
root=$(cd "$here/../../.." && pwd -P)
out=$(mktemp -d "${TMPDIR:-/tmp}/ptsrk-hilbert-forward.XXXXXX")
out=$(cd "$out" && pwd -P)
echo "Forward evidence in $out"
export PTSRK_DEV_BUILD_DIR="$out/dune"
cd "$root/mm0-compiler/rocq"
dune build --root . --build-dir "$PTSRK_DEV_BUILD_DIR" theories/mm0_compiler/forward/Binder.vo \
  theories/mm0_compiler/forward/Catalogue.vo theories/mm0_compiler/forward/Brackets.vo \
  theories/mm0_compiler/forward/Total.vo > "$out/build.log" 2>&1 ||
  { tail -30 "$out/build.log"; exit 1; }
bash "$root/mm0-compiler/hilbert-reader/build.sh" "$compiler" "$out/reader" > "$out/reader.log" 2>&1 ||
  { tail -30 "$out/reader.log"; exit 1; }
base="$out/dune/default/theories"
flags=(-Q "$base" PTSrk -Q "$base/CombinatoryLogic-rk" PTSrk.Combinatory
  -Q "$base/Interpretation_of_R" Interpretation_of_R
  -Q "$base/NormalizationComplexity" PTSrk.NormalizationComplexity
  -Q "$base/mm0_compiler/pilot" PTSrk.MM0Compiler.Pilot
  -Q "$base/mm0_compiler/reader" PTSrk.MM0Compiler.Reader
  -Q "$base/mm0_compiler/forward" PTSrk.MM0Compiler.Forward)
mkdir "$out/probe"
cp "$here/ForwardChecks.v" "$out/probe/"
cd "$out/probe"
flags+=(-Q "$out/probe" ForwardTest)
rocq compile -q -w -overriding-logical-loadpath "${flags[@]}" ForwardChecks.v > checks.log 2>&1
cat > Extract.v <<'ROCQ'
From Stdlib Require Import Extraction ExtrOcamlBasic ExtrOcamlNatInt.
From ForwardTest Require Import ForwardChecks.
Set Extraction Output Directory ".".
Extraction "catalogue.ml" sample.
ROCQ
rocq compile -q -w -overriding-logical-loadpath "${flags[@]}" Extract.v > extract.log 2>&1
cp "$here/catalogue-driver.ml" driver.ml
ocamlopt -o "$out/producer" catalogue.mli catalogue.ml driver.ml
node "$here/forward.mjs" "$compiler" "$out/reader" "$out" | tee "$out/tests.log"
cd "$out"
rocq check -bytecode-compiler yes -o "${flags[@]}" ForwardTest.ForwardChecks \
  PTSrk.MM0Compiler.Forward.Search PTSrk.Ranks > kernel.log 2>&1 ||
  { tail -30 kernel.log; exit 1; }
if [[ -n ${PTSRK_PRISTINE_THEORIES:-} ]]; then
  rocq check -bytecode-compiler yes -o -Q "$PTSRK_PRISTINE_THEORIES" PTSrk PTSrk.Ranks > pristine.log 2>&1
  sed -n '/^CONTEXT SUMMARY/,$p' pristine.log > pristine-context
  sed -n '/^CONTEXT SUMMARY/,$p' kernel.log > kernel-context
  test -s pristine-context && cmp pristine-context kernel-context
  echo "Recursive kernel and pristine contexts match."
fi
