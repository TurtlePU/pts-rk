#!/usr/bin/env bash
# Run from the project root. Only the temporary TeX configuration needs Bash.
set -euo pipefail
python_bin="${1:-python3}"
stem="${2:-Explicit_PTSrk}"
case "$stem" in
    Explicit_PTSrk) build=_build ;;
    Explicit-PTS-rk-extended) build=_build/extended ;;
    *) echo "Unknown manuscript: $stem" >&2; exit 2 ;;
esac
for tool in "$python_bin" texlua xelatex bibtex kpsewhich; do
    command -v "$tool" >/dev/null || { echo "Missing $tool. See README.md." >&2; exit 1; }
done

# Some minimal Debian images have TeX Live files but no generated indexes,
# format files or font maps. Use only a temporary private tree in that case.
dist=/usr/share/texlive/texmf-dist
if [[ -f "$dist/tex/latex/amscls/amsproc.cls" ]] &&
   { ! kpsewhich amsproc.cls >/dev/null || ! kpsewhich -engine=xetex xelatex.fmt >/dev/null; }; then
    echo "Preparing a temporary XeLaTeX format from installed TeX Live files."
    private_dir=$(mktemp -d)
    trap 'rm -rf -- "$private_dir"' EXIT
    export TEXMFROOT=/usr/share/texlive TEXMFDIST="$dist" TEXMFMAIN=/usr/share/texmf
    export TEXMFVAR="$private_dir/var" TEXMFCONFIG="$private_dir/cfg" TEXMFCACHE="$private_dir/cache"
    export TEXMF="{$TEXMFCONFIG,$TEXMFVAR,/etc/texmf,$TEXMFMAIN,$TEXMFDIST}" TEXMFDBS="$TEXMFVAR"
    mkdir -p "$TEXMFCONFIG/web2c" "$TEXMFVAR/web2c/xetex" "$TEXMFCACHE" _build
    echo 'xelatex xetex language.dat -etex xelatex.ini' > "$TEXMFCONFIG/web2c/fmtutil.cnf"
    {
        for family in cm cmextra cyrillic euler latxfont symbols; do
            echo "MixedMap $family.map"
        done
        if kpsewhich lm.map >/dev/null; then echo 'Map lm.map'; fi
    } > "$TEXMFCONFIG/web2c/updmap.cfg"
    if ! (updmap-user --nohash && fmtutil-user --byfmt xelatex) > _build/setup.log 2>&1; then
        tail -40 _build/setup.log >&2
        exit 1
    fi
fi

"$python_bin" tools/rocq-listing.py
texlua check_source.lua "$stem.tex"
"$python_bin" build.py "$stem"
test -s "$stem.pdf"
texlua tools/check-rocq-links.lua "$stem.pdf" "$stem.tex"
log="$build/$stem.log"
test -s "$log"
if grep -E 'undefined (references|citations)|Warning: (Reference|Citation) .*undefined|Missing character:|multiply defined|Overfull .[hv]box' "$log"; then
    echo "Review the last XeLaTeX pass in $log." >&2
    exit 1
fi
echo "Source and PDF checks passed."
