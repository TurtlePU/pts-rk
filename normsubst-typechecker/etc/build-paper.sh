#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd -P)
root=$(dirname "$here")
out=$(mktemp -d "${TMPDIR:-/tmp}/normsubst-paper.XXXXXX")
printf 'Paper build directory %s\n' "$out"
python3 "$here/literate.py" --weave "$out"
python3 "$here/literate.py" --listing "$out"
cmp "$out/typechecker.kt" "$here/typechecker.kt"
cmp "$out/typechecker.wat" "$root/typechecker.wat"
if grep -En 'Missing character:|Overfull \\[hv]box|Package hyperref Warning:|LaTeX Warning: (There were undefined|(Citation|Reference) .* undefined|Empty bibliography)' "$out/typechecker.log"; then
    exit 1
fi
texlua "$here/check-references.lua" "$out/typechecker.pdf" "$root/typechecker.lkt" "$here/references.bib"
texlua "$here/check-overlays.lua" "$out/typechecker.pdf" "$root/typechecker.lkt"
texlua "$here/extract-pdf.lua" "$out/typechecker.pdf" "$out/recovered"
for source in typechecker.lkt typechecker.wat etc/{typechecker.kt,helpers.kt,preamble.tex,Compare.kt,compare.mjs,KernelExamples.v}; do
    cmp "$root/$source" "$out/recovered/$source"
done
cp "$out/typechecker.pdf" "$out/typechecker.listing.pdf" "$root/"
