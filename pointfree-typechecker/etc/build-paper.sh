#!/usr/bin/env bash
set -euo pipefail
if (( $# )); then echo "Usage: bash build-paper.sh" >&2; exit 2; fi
here=$(cd "$(dirname "$0")" && pwd -P)
root=$(dirname "$here")
out=$(mktemp -d "${TMPDIR:-/tmp}/pointfree-paper.XXXXXX")
printf 'Paper build directory %s\n' "$out"
python3 "$here/literate.py" --weave "$out"
if grep -En 'Missing character:|Overfull \\[hv]box|Package hyperref Warning:|LaTeX Warning: (There were undefined|(Citation|Reference) .* undefined|Empty bibliography)' "$out/typechecker.log"; then
    exit 1
fi
texlua "$here/check-references.lua" "$out/typechecker.pdf" "$root/typechecker.lkt" "$here/references.bib"
texlua "$here/check-overlays.lua" "$out/typechecker.pdf" "$root/typechecker.lkt"
mkdir "$out/attachments"
texlua "$here/extract-pdf.lua" "$out/typechecker.pdf" "$out/attachments"
for source in typechecker.lkt typechecker.wat etc/typechecker.kt etc/helpers.kt etc/preamble.tex; do
    cmp "$root/$source" "$out/attachments/$source"
done
python3 "$here/literate.py" --source "$out/attachments/typechecker.lkt" --wat "$out/recovered.wat"
cmp "$out/typechecker.wat" "$out/recovered.wat"
cmp "$out/typechecker.wat" "$root/typechecker.wat"
cp "$out/typechecker.tex" "$here/"
cp "$out/typechecker.pdf" "$root/"
mkdir -p "$root/../typechecker"
cp "$out/typechecker.listing.pdf" "$root/../typechecker/"
