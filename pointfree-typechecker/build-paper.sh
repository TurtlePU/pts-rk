#!/usr/bin/env bash
set -euo pipefail
if (( $# )); then echo "Usage: bash build-paper.sh" >&2; exit 2; fi
here=$(cd "$(dirname "$0")" && pwd -P)
out=$(mktemp -d "${TMPDIR:-/tmp}/pointfree-paper.XXXXXX")
printf 'Paper build directory %s\n' "$out"
python3 "$here/literate.py" --weave "$out"
if grep -En 'Missing character:|Overfull \\[hv]box|Package hyperref Warning:|LaTeX Warning: (There were undefined|(Citation|Reference) .* undefined|Empty bibliography)' "$out/typechecker.log"; then
    exit 1
fi
texlua "$here/check-references.lua" "$out/typechecker.pdf" "$here/typechecker.lkt" "$here/references.bib"
texlua "$here/check-overlays.lua" "$out/typechecker.pdf" "$here/typechecker.lkt"
mkdir "$out/attachments"
texlua "$here/extract-pdf.lua" "$out/typechecker.pdf" "$out/attachments"
for source in typechecker.lkt typechecker.kt helpers.kt preamble.tex; do
    cmp "$here/$source" "$out/attachments/$source"
done
python3 "$here/literate.py" --source "$out/attachments/typechecker.lkt" --wat "$out/recovered.wat"
cmp "$out/pointfree.wat" "$out/recovered.wat"
cmp "$out/pointfree.wat" "$here/wasm-from-kotlin/pointfree.wat"
cp "$out/typechecker.tex" "$out/typechecker.pdf" "$here/"
