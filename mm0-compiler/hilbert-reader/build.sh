#!/usr/bin/env bash
set -euo pipefail
if [[ $# != 2 ]]; then echo "Usage: bash build.sh COMPILER_BUILD READER_BUILD" >&2; exit 2; fi
compiler=$(cd "$1" && pwd -P)
mkdir -p "$2"
out=$(cd "$2" && pwd -P)
here=$(cd "$(dirname "$0")" && pwd -P)
root=$(cd "$here/../.." && pwd -P)
export PTSRK_DEV_BUILD_DIR="${PTSRK_DEV_BUILD_DIR:-$out/dune}"
cd "$root/mm0-compiler/rocq"
dune build --root . --build-dir "$PTSRK_DEV_BUILD_DIR" theories/mm0_compiler/binary/native/RoundTrip.vo
base="$PTSRK_DEV_BUILD_DIR/default/theories"
cd "$out"
cat > Extract.v <<'ROCQ'
From Stdlib Require Import Extraction ExtrOcamlBasic ExtrOcamlNatInt ExtrOcamlZInt.
From PTSrk.MM0Compiler.Reader Require Import Ground.
From PTSrk.Combinatory Require Import MM0NativeSyntax.
From PTSrk.MM0Compiler.NativeBinary Require RoundTrip.
From PTSrk.MM0Compiler.Binary Require NativeWire.
Definition ground_check := Ground.read.
Definition encode_pair := NativeWire.encode.
Definition read_export := RoundTrip.read None.
Definition export_pair := RoundTrip.export.
Set Extraction Output Directory ".".
Extraction "reader.ml" ground_check encode_pair export_pair read_export MM0NativeSyntax.decode_term MM0NativeSyntax.quote_nat.
ROCQ
rocq compile -q -w -overriding-logical-loadpath -Q "$base" PTSrk \
  -Q "$base/CombinatoryLogic-rk" PTSrk.Combinatory \
  -Q "$base/Interpretation_of_R" Interpretation_of_R \
  -Q "$base/mm0_compiler/reader" PTSrk.MM0Compiler.Reader \
  -Q "$base/NormalizationComplexity" PTSrk.NormalizationComplexity \
  -Q "$base/mm0_compiler/pilot" PTSrk.MM0Compiler.Pilot \
  -Q "$base/mm0_compiler/forward" PTSrk.MM0Compiler.Forward \
  -Q "$base/mm0_compiler/binary" PTSrk.MM0Compiler.Binary \
  -Q "$base/mm0_compiler/binary/native" PTSrk.MM0Compiler.NativeBinary Extract.v
cp "$here/read.ml" .
cp "$here/native_nat.ml" .
ocamlopt -o read reader.mli reader.ml native_nat.ml read.ml
"${KOTLINC:-kotlinc}" -Werror -cp "$compiler/compiler.jar" "$here/Trace.kt" -d trace.jar
