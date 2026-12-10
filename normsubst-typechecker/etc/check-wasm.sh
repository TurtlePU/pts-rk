#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd -P)
reference=${POINTFREE_DIR:-$here/../../pointfree-typechecker}
out=$(mktemp -d "${TMPDIR:-/tmp}/normsubst-wasm.XXXXXX")
printf 'Wasm comparison directory %s\n' "$out"
wat2wasm "$here/../typechecker.wat" -o "$out/normsubst.wasm"
wat2wasm "$reference/archive/66-scheme/typechecker.wat" -o "$out/catalogue.wasm"
wat2wasm "$reference/typechecker.wat" -o "$out/pointfree.wasm"
wasm-validate "$out/normsubst.wasm"
wasm-validate "$out/pointfree.wasm"
bash "$here/check.sh" --vectors "$out/cases.tsv"
node "$here/compare.mjs" "$out/normsubst.wasm" "$out/pointfree.wasm" "$out/cases.tsv" "$out/catalogue.wasm" "$reference/etc/archive-codec.mjs"
