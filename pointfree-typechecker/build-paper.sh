#!/usr/bin/env bash
set -euo pipefail
if (( $# )); then echo "Usage: bash build-paper.sh" >&2; exit 2; fi
here=$(cd "$(dirname "$0")" && pwd -P)
out=$(mktemp -d "${TMPDIR:-/tmp}/pointfree-paper.XXXXXX")
printf 'Paper build directory %s\n' "$out"
python3 "$here/literate.py" --weave "$out"
if grep -En 'Missing character:|Overfull \\[hv]box|Package hyperref Warning:|LaTeX Warning: (There were undefined|(Citation|Reference) .* undefined|Empty bibliography)' "$out/Typechecker.log"; then
    exit 1
fi
texlua "$here/check-references.lua" "$out/Typechecker.pdf" "$here/Typechecker.lkt" "$here/references.bib"
mkdir "$out/attachments"
texlua "$here/extract-pdf.lua" "$out/Typechecker.pdf" "$out/attachments"
for source in Typechecker.lkt Typechecker.kt Helpers.kt; do
    cmp "$here/$source" "$out/attachments/$source"
done
paper=Typechecker-for-pointfree-PTSrk
cp "$out/Typechecker.tex" "$here/$paper.tex"
cp "$out/Typechecker.pdf" "$here/$paper.pdf"
