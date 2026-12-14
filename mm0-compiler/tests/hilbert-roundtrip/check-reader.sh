#!/usr/bin/env bash
set -euo pipefail
if [[ $# != 1 ]]; then echo "Usage: bash check-reader.sh COMPILER_BUILD" >&2; exit 2; fi
compiler=$(cd "$1" && pwd -P)
here=$(cd "$(dirname "$0")" && pwd -P)
root=$(cd "$here/../../.." && pwd -P)
out=$(mktemp -d "${TMPDIR:-/tmp}/ptsrk-hilbert-readback.XXXXXX")
out=$(cd "$out" && pwd -P)
echo "Reader evidence in $out"
export PTSRK_DEV_BUILD_DIR="$out/dune"
bash "$root/mm0-compiler/hilbert-reader/build.sh" "$compiler" "$out" > "$out/build.log" 2>&1 ||
  { tail -30 "$out/build.log"; exit 1; }
base="$out/dune/default/theories"
flags=(-Q "$base" PTSrk -Q "$base/CombinatoryLogic-rk" PTSrk.Combinatory
       -Q "$base/Interpretation_of_R" Interpretation_of_R
       -Q "$base/NormalizationComplexity" PTSrk.NormalizationComplexity
       -Q "$base/mm0_compiler/reader" PTSrk.MM0Compiler.Reader)
mkdir "$out/probe"
cp "$here/ReaderChecks.v" "$out/probe/"
cd "$out"
rocq compile -q -w -overriding-logical-loadpath "${flags[@]}" -Q "$out/probe" ReaderTest probe/ReaderChecks.v > checks.log 2>&1 ||
  { tail -20 checks.log; exit 1; }
node "$here/reader.mjs" "$compiler" "$out" "$out/fixtures" | tee tests.log
rocq check -bytecode-compiler yes -o "${flags[@]}" -Q "$out/probe" ReaderTest \
  ReaderTest.ReaderChecks PTSrk.MM0Compiler.Reader.Ground PTSrk.Ranks > kernel.log 2>&1 ||
  { tail -20 kernel.log; exit 1; }
# The pristine Ranks object comes from the independently pinned upstream build.
if [[ -n ${PTSRK_PRISTINE_THEORIES:-} ]]; then
  rocq check -bytecode-compiler yes -o -Q "$PTSRK_PRISTINE_THEORIES" PTSrk PTSrk.Ranks > pristine.log 2>&1
  sed -n '/^CONTEXT SUMMARY/,$p' pristine.log > pristine-context
  sed -n '/^CONTEXT SUMMARY/,$p' kernel.log > kernel-context
  test -s pristine-context && cmp pristine-context kernel-context
  echo "Recursive kernel and pristine contexts match."
fi
