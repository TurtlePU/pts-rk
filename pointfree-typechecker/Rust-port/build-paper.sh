#!/usr/bin/env bash
# Weave the manuscript with the project's Markdown–TeX runtime.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd -P)
case ${1:-rust} in
    rust) src=$here; paper=Typechecker-for-pointfree-PTSrk-in-Rust; files=(hilbert.rs hilbert.table verify.rs) ;;
    wat)  src=$here/../wasm-port; paper=Typechecker-for-pointfree-PTSrk-in-WebAssembly; files=(hilbert.wat verify.mjs) ;;
    *) echo 'usage: bash build-paper.sh [rust|wat]' >&2; exit 2 ;;
esac
out=$(mktemp -d "${TMPDIR:-/tmp}/hilbert-paper.XXXXXX")
printf 'Paper build directory %s\n' "$out"
python3 "$here/tangle.py" --paper "$src/$paper.tex" --check
python3 "$here/tangle.py" --paper "$src/$paper.tex" --out "$out"
cp "$src/$paper.tex" "$here/preamble.tex" "$here/../references.bib" "$out/"
runtime=${HILBERT_MARKDOWN_DIR:-$here/../../latex}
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
python3 "$here/highlight.py" "${files[@]}"
export TEXMFCACHE="${TEXMFCACHE:-$PWD/tex-cache}"
export TEXMFVAR="${TEXMFVAR:-$PWD/tex-cache}"
mkdir -p "$PWD/tex-cache"
# Packaged Biber extracts an executable on macOS. Concurrent builds need distinct temporary directories.
if ! TMPDIR="$PWD" latexmk -lualatex -interaction=nonstopmode -halt-on-error "$paper.tex" > build.log 2>&1; then
    tail -60 build.log >&2
    exit 1
fi
if grep -En 'Missing character:|Overfull \\[hv]box|Package hyperref Warning:|LaTeX Warning: (There were undefined|(Citation|Reference) .* undefined|Empty bibliography)' "$paper.log"; then
    exit 1
fi
grep -q '\\entry{' "$paper.bbl"
mkdir pdf-sources
texlua "$here/../extract-pdf.lua" "$paper.pdf" pdf-sources "${1:-rust}"
for file in "${files[@]}"; do cmp "$file" "pdf-sources/$file"; done
texlua "$here/../check-references.lua" "$paper.pdf" "$paper.tex" references.bib
cp "$paper.pdf" "$src/"
