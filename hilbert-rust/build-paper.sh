#!/usr/bin/env bash
# Weave the manuscript with the project's Markdown–TeX runtime.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd -P)
out=$(mktemp -d "${TMPDIR:-/tmp}/hilbert-paper.XXXXXX")
printf 'Paper build directory %s\n' "$out"
python3 "$here/tangle.py" --check
python3 "$here/tangle.py" --out "$out"
cp "$here"/{Hilbert-PTS-rk.tex,preamble.tex} "$out/"
runtime=${HILBERT_MARKDOWN_DIR:-$here/../latex}
if [[ -f "$runtime/markdown.cls" ]]; then
    cp -R "$runtime/markdown.cls" "$runtime/markdown.sty" "$runtime/markdown" "$out/"
else
    # Upstream's traditional TeX checkout can build the same edition.
    base=https://raw.githubusercontent.com/akuklev/pts-rk/a96529e73f31e20c97e795678aee1b252a1a7e5f/latex
    mkdir -p "$out/markdown"
    for file in markdown.cls markdown.sty markdown/{markdown.lua,markdown.tex,markdown-parser.lua,markdown-unicode-data.lua,markdownthemewitiko_markdown_defaults.sty,markdownthemewitiko_markdown_defaults.tex}; do
        curl -fsSL "$base/$file" -o "$out/$file"
    done
fi
cd "$out"
export TEXMFCACHE="${TEXMFCACHE:-$PWD/tex-cache}"
export TEXMFVAR="${TEXMFVAR:-$PWD/tex-cache}"
mkdir -p "$PWD/tex-cache"
if ! latexmk -lualatex -interaction=nonstopmode -halt-on-error Hilbert-PTS-rk.tex > build.log 2>&1; then
    tail -60 build.log >&2
    exit 1
fi
if grep -En 'Missing character:|Overfull \\[hv]box|Package hyperref Warning:|LaTeX Warning: (There were undefined|Reference .* undefined)' Hilbert-PTS-rk.log; then
    exit 1
fi
mkdir pdf-sources
texlua "$here/pdf-sources.lua" Hilbert-PTS-rk.pdf pdf-sources
for file in hilbert.rs hilbert.table verify.rs; do cmp "$file" "pdf-sources/$file"; done
cp Hilbert-PTS-rk.pdf "$here/"
