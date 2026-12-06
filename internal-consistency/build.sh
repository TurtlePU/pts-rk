#!/usr/bin/env bash
set -euo pipefail
paper=$(cd "$(dirname "$0")" && pwd)
shared="$paper/style"
stem=internal-consisteny
edition_dir="$paper"
if [[ $# -gt 1 ]]; then
  echo "usage: $0 [--archived]" >&2
  exit 2
fi
case "${1:-}" in
  ""|--updated) ;;
  --archived) stem=Internal-consistency; edition_dir="$paper/archive/h-r" ;;
  *) echo "usage: $0 [--archived]" >&2; exit 2 ;;
esac
work=$(mktemp -d /tmp/pts-rk-internal-paper.XXXXXX)
echo "$work"
python3 "$paper/check-listings.py" --build-dir "$work" "$@"
for part in markdown.cls markdown.sty markdown verified-badges.sty badges; do
  ln -s "$shared/$part" "$work/$part"
done
cp -R "$shared/tex" "$work/tex"
if [[ $stem == Internal-consistency ]]; then
  cat "$edition_dir/disclosure.tex" >> "$work/tex/preamble.tex"
else
  cat "$paper/tex/disclosure.tex" >> "$work/tex/preamble.tex"
fi
cat "$paper/tex/sources.tex" >> "$work/tex/preamble.tex"
if [[ $stem == internal-consisteny ]]; then
  cat "$paper/tex/math-notation.tex" >> "$work/tex/preamble.tex"
fi
cp "$edition_dir/$stem.tex" "$work/Internal-consistency.tex"
cp "$edition_dir/bibliography.bib" "$work/"
mkdir "$work/texmf-var"
export TEXMFVAR="$work/texmf-var"
export TEXMFCACHE="$work/texmf-var"
cd "$work"
if ! latexmk -lualatex -interaction=nonstopmode -halt-on-error Internal-consistency.tex > build.log 2>&1; then
  tail -60 build.log >&2
  exit 1
fi
texlua "$paper/check-badges.lua"
cp Internal-consistency.pdf "$edition_dir/$stem.pdf"
