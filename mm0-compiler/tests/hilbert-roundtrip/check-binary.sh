#!/usr/bin/env bash
set -euo pipefail
if [[ $# != 1 ]]; then echo "Usage: bash check-binary.sh COMPILER_BUILD" >&2; exit 2; fi
compiler=$(cd "$1" && pwd -P)
here=$(cd "$(dirname "$0")" && pwd -P)
root=$(cd "$here/../../.." && pwd -P)
: "${PTSRK_PRISTINE_THEORIES:?Set the absolute pinned pristine theories directory}"
out=$(mktemp -d "${TMPDIR:-/tmp}/ptsrk-hilbert-binary.XXXXXX")
out=$(cd "$out" && pwd -P)
echo "Binary evidence in $out"
export PTSRK_DEV_BUILD_DIR="$out/dune"
cd "$root/mm0-compiler/rocq"
targets=(theories/mm0_compiler/binary/{Emit,Calibration,Tables,Conversion,Production}.vo theories/mm0_compiler/binary/native/RoundTrip.vo theories/mm0_compiler/forward/{Binder,Catalogue,Total}.vo)
dune build --root . --build-dir "$PTSRK_DEV_BUILD_DIR" "${targets[@]}" > "$out/build.log" 2>&1 || { tail -30 "$out/build.log"; exit 1; }
bash "$root/mm0-compiler/hilbert-reader/build.sh" "$compiler" "$out/reader" > "$out/reader.log" 2>&1
base="$out/dune/default/theories"
flags=(-Q "$base" PTSrk -Q "$base/CombinatoryLogic-rk" PTSrk.Combinatory
  -Q "$base/Interpretation_of_R" Interpretation_of_R -Q "$base/NormalizationComplexity" PTSrk.NormalizationComplexity)
for lib in Forward Reader Pilot Binary; do
  dir=$(echo "$lib" | tr '[:upper:]' '[:lower:]'); flags+=(-Q "$base/mm0_compiler/$dir" "PTSrk.MM0Compiler.$lib")
done

# Use the independently checked milestone 3 bodies and original native pins.
baseline="$root/mm0-compiler/fixtures/roundtrip"
(cd "$baseline" && shasum -a 256 -c SHA256SUMS)
mkdir "$out/cases"
for case in K1 S1 K12 P1 UniformI; do
  cp -R "$baseline/$case" "$out/cases/"
done
python3 "$here/raw-rules.py" theories/CombinatoryLogic-rk/CombinatoryPTS-rk.mm0 > "$out/RawRules.v"
cmp "$out/RawRules.v" theories/mm0_compiler/binary/RawRules.v
for case in K1 S1 K12 P1 UniformI; do
  python3 "$here/fixed-sections.py" "$out/cases/$case/theorem.mmb" > "$out/Fixed.v"
  cmp "$out/Fixed.v" theories/mm0_compiler/binary/Fixed.v
done
mkdir "$out/probe"
cp "$here"/{ForwardChecks,BinaryChecks}.v "$out/probe/"
cd "$out/probe"
flags+=(-Q "$base/mm0_compiler/binary/native" PTSrk.MM0Compiler.NativeBinary -Q "$out/probe" BinaryTest)
for unit in ForwardChecks BinaryChecks; do
  rocq compile -q -w -overriding-logical-loadpath "${flags[@]}" "$unit.v" > "$unit.log" 2>&1
done
cat > Extract.v <<'ROCQ'
From Stdlib Require Import Extraction ExtrOcamlBasic ExtrOcamlNatInt ExtrOcamlZInt.
From BinaryTest Require BinaryChecks.
Set Extraction Output Directory ".".
Extraction "binary.ml" BinaryChecks.export_fixture BinaryChecks.exact_fixture BinaryChecks.inspect_bytes
  BinaryChecks.check_bytes BinaryChecks.read_ops BinaryChecks.make_file BinaryChecks.read_ground
  BinaryChecks.fixture BinaryChecks.pointer_file.
ROCQ
rocq compile -q -w -overriding-logical-loadpath "${flags[@]}" Extract.v > extract.log 2>&1
cp "$here/binary-driver.ml" driver.ml
ocamlopt -w -3 -o "$out/binary-test" binary.mli binary.ml driver.ml
node "$here/binary.mjs" "$compiler" "$out/reader" "$out/cases" "$out" | tee "$out/tests.log"
cd "$out"
rocq check -bytecode-compiler yes -o "${flags[@]}" BinaryTest.BinaryChecks PTSrk.Ranks > kernel.log 2>&1
rocq check -bytecode-compiler yes -o -Q "$PTSRK_PRISTINE_THEORIES" PTSrk PTSrk.Ranks > pristine.log 2>&1
sed -n '/^CONTEXT SUMMARY/,$p' pristine.log > pristine-context
sed -n '/^CONTEXT SUMMARY/,$p' kernel.log > kernel-context
test -s pristine-context && cmp pristine-context kernel-context
echo "Recursive kernel and pristine contexts match."
