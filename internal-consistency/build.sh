#!/usr/bin/env bash
set -euo pipefail
paper=$(cd "$(dirname "$0")" && pwd)
shared="$paper/style"
work=$(mktemp -d /tmp/pts-rk-internal-paper.XXXXXX)
echo "$work"
python3 "$paper/check-listings.py" --build-dir "$work"
for part in markdown.cls markdown.sty markdown verified-badges.sty badges; do
  ln -s "$shared/$part" "$work/$part"
done
cp -R "$shared/tex" "$work/tex"
cat "$paper/tex/disclosure.tex" "$paper/tex/sources.tex" >> "$work/tex/preamble.tex"
cp "$paper"/{Internal-consistency.tex,bibliography.bib} "$work/"
mkdir "$work/texmf-var"
export TEXMFVAR="$work/texmf-var"
export TEXMFCACHE="$work/texmf-var"
cd "$work"
if ! latexmk -lualatex -interaction=nonstopmode -halt-on-error Internal-consistency.tex > build.log 2>&1; then
  tail -60 build.log >&2
  exit 1
fi
texlua "$paper/check-badges.lua"
cp Internal-consistency.pdf "$paper/"
