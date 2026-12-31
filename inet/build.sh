#!/bin/bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/pts-rk-inet.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
export JOBS=${JOBS:-8}
if ! [[ $JOBS =~ ^([1-9]|[1-5][0-9]|6[0-4])$ ]]; then
  echo "JOBS must be between 1 and 64" >&2
  exit 1
fi
cd "$here/.."
find theories -name '*.v' | LC_ALL=C sort > "$work/Sources"
tar -cf - -T "$work/Sources" | (cd "$work" && tar -xf -)
python3 "$here/qualify.py" "$PWD" "$work"
cd "$work"
rocq makefile -Q theories PTSrk -f Sources -o Makefile.rules
make -j "$JOBS" -f Makefile.rules \
  theories/ExplicitPTS/research/RadixMinimizeExtraction.vos \
  theories/ExplicitPTS/research/RadixExamples.vos
cp "$here"/{Extract.v,Examples.v,row_cache.ml,dump.ml} .
rocq compile -Q theories PTSrk -vok Extract.v
rocq compile -Q theories PTSrk -vok Examples.v
python3 "$here/examples.py"
ocamlopt -w -A -O2 -o enumerate unix.cmxa row_cache.ml Extracted.mli Extracted.ml dump.ml
ulimit -s 64000
./enumerate
python3 "$here/pack.py" compact_machine.raw tree_machine.raw
gzip -n -c compact_machine.json > compact_machine.json.gz
gzip -n -c tree_machine.json > tree_machine.json.gz
python3 "$here/verify.py" compact_machine.json.gz tree_machine.json.gz
mkdir -p "$here/generated"
cp compact_machine.json.gz tree_machine.json.gz compact-examples.json "$here/generated/"
