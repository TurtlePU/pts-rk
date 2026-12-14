#!/usr/bin/env bash
set -euo pipefail
paper=$(cd "$(dirname "$0")" && pwd)
shared="$paper/style"
stem=PTSrk_internal-consistency
if [[ $# -gt 1 || ( $# -eq 1 && $1 != --updated ) ]]; then
  echo "usage: $0 [--updated]" >&2
  exit 2
fi
work=$(mktemp -d /tmp/pts-rk-internal-paper.XXXXXX)
echo "$work"
python3 "$paper/check-listings.py" --build-dir "$work" "$@"
for part in markdown.cls markdown.sty markdown verified-badges.sty badges; do
  ln -s "$shared/$part" "$work/$part"
done
cp -R "$shared/tex" "$work/tex"
cat "$paper/tex/disclosure.tex" "$paper/tex/sources.tex" "$paper/tex/math-notation.tex" >> "$work/tex/preamble.tex"
cp "$paper/$stem.tex" "$paper/bibliography.bib" "$work/"
mkdir "$work/texmf-var"
export TEXMFVAR="$work/texmf-var"
export TEXMFCACHE="$work/texmf-var"
cd "$work"
if ! latexmk -lualatex -interaction=nonstopmode -halt-on-error "$stem.tex" > build.log 2>&1; then
  tail -60 build.log >&2
  exit 1
fi
texlua "$paper/check-badges.lua" "$stem.pdf"
cp "$stem.pdf" "$paper/"
