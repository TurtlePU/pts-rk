#!/usr/bin/env bash
# Build the Markdown–TeX article against the same class and preamble as PTS-rk.
set -euo pipefail
paper=$(cd "$(dirname "$0")" && pwd -P)
root=$(cd "$paper/.." && pwd -P)
work=$(mktemp -d "${TMPDIR:-/tmp}/ptsrk-cumulative-paper.XXXXXXXX")
cd "$work"
echo "Build directory: $PWD"
for part in markdown.cls markdown.sty markdown badges verified-badges.sty bibliography.bib; do
    ln -s "$root/latex/$part" "$part"
done
cp -R "$root/latex/tex" tex
cat >> tex/preamble.tex <<'TEX'
\addbibresource{cumulative.bib}
\usepackage{embedfile}
\newunicodechar{μ}{\ensuremath{\mu}}
\AtBeginBibliography{\emergencystretch=1em}
\embedfile[filespec=Rocq-sources.zip,mimetype=application/zip,desc={Rocq proofs for cumulative product ranks}]{Rocq-sources.zip}
\DeclareRobustCommand{\checked}{\hyperref[checked]{\includegraphics[height=1.5ex]{badges/rocq-formalized.pdf}}}
TEX
cp "$paper/PTS-crk.tex" "$paper/cumulative.bib" .
python3 - "$root" <<'PY'
from pathlib import Path
import sys
import zipfile
base = Path(sys.argv[1])
sources = base / "theories/Cumulative"
with zipfile.ZipFile("Rocq-sources.zip", "w") as archive:
    support = [base / "cumulative" / name for name in ("check.sh", "checker.py", "test_checker.py")]
    for source in sorted([*sources.glob("*.v"), sources / "dune", *support]):
        info = zipfile.ZipInfo(source.relative_to(base).as_posix())
        archive.writestr(info, source.read_bytes(), compress_type=zipfile.ZIP_DEFLATED)
PY
mkdir texmf-var
export TEXMFVAR="$PWD/texmf-var" TEXMFCACHE="$PWD/texmf-var"
if ! latexmk -lualatex -interaction=nonstopmode -halt-on-error PTS-crk.tex > build.log 2>&1; then
    tail -45 build.log >&2
    exit 1
fi
if grep -E 'undefined references|Citation .+ undefined|Reference .+ undefined|Missing character:|Overfull \\hbox' PTS-crk.log; then
    exit 1
fi
if grep -F ':::' _markdown_PTS-crk/*.md.tex; then
    echo 'Unparsed theorem or proof fence in the rendered source.' >&2
    exit 1
fi
texlua "$paper/check-paper.lua" PTS-crk.pdf
cp PTS-crk.pdf "$paper/"
