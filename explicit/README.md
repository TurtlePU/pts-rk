# Explicit PTS-rk

This subproject contains the 12 December 2026 research note on PTS-rk certificates with explicit β-conversion steps, its typesetting tools and executable checks for the algorithms in the paper.

**[Read the paper](Explicit-PTS-rk.pdf)** · **[Edit the manuscript](Explicit-PTS-rk.tex)** · **[Development handoff](HANDOFF.md)**

## Build and verify

From the repository root, run the following command. The Markdown parser and style files are included, so the build works offline once the dependencies below are installed.

```sh
make -C explicit verify
```

This runs the example checks, parses the manuscript, rebuilds the PDF and checks the final LaTeX log. The commands below run from the `explicit/` directory.

| Task | Command | Dependencies |
|---|---|---|
| Run algorithm checks only | `make test` or `python3 check_examples.py` | Python 3, standard library only |
| Parse the source and build the PDF | `make pdf` | Python 3, Bash, Make and TeX Live |
| Inspect the final typesetting log | Open `_build/Explicit-PTS-rk.log` | A completed build |

The Make targets use XeLaTeX, BibTeX, texlua and kpsewhich. A full TeX Live distribution with Latin Modern, the AMS classes, natbib, orcidlink and the packages listed in [the preamble](tex/preamble.tex) is sufficient. On minimal Debian images with TeX Live installed but missing generated indexes or formats, the wrapper tries a private temporary XeLaTeX format and font maps. It does not install software or change system settings. See `_build/setup.log` if that step fails.

With a configured TeX Live installation you can also run the three steps directly.

```sh
python3 check_examples.py
texlua check_source.lua
python3 build.py
```

## Source map

| Path | Role |
|---|---|
| [Explicit-PTS-rk.tex](Explicit-PTS-rk.tex) | Editable LaTeX.md manuscript, including title block, abstract, proofs and table |
| [bibliography.bib](bibliography.bib) | BibTeX entries for natbib author–year citations with plainnat |
| [tex/](tex/) | Preamble, notation and layout of the disclosure |
| [check_examples.py](check_examples.py) | Deterministic tests of substitution, input handling, layout and routing |
| [check_source.lua](check_source.lua) | Runs the bundled Markdown parser and checks labels, displays, proofs and citation keys |
| [build.py](build.py) | Translates the manuscript’s LaTeX.md subset, then runs XeLaTeX and BibTeX |
| [tools/build-paper.sh](tools/build-paper.sh) | TeX setup, parser check, portable build and final log checks |
| `markdown.cls`, `markdown.sty`, [markdown/](markdown/) | Bundled native Markdown toolchain |

## Optional native build

The portable renderer handles the subset used in this paper. For changes to Markdown syntax, check both the parser and the portable renderer. A full native build also needs LuaLaTeX, latexmk, luacode and lt3luabridge. In a separate working copy, run

```sh
latexmk -lualatex -interaction=nonstopmode -halt-on-error Explicit-PTS-rk.tex
```

The native parser and portable PDF build were tested. The full native LuaLaTeX build remains unverified.

## Provenance

The [PTS-rk source](https://github.com/akuklev/pts-rk/blob/main/latex/PTS-rk.tex) supplies the article style. The [internal consistency manuscript](https://github.com/akuklev/pts-rk/blob/e6b63fe9a61b97e7a4b9f8457eb161b4e593451e/internal-consistency/internal-consisteny.tex) supplies the header design and author order. The bundled Markdown files come from its [style directory](https://github.com/akuklev/pts-rk/tree/e6b63fe9a61b97e7a4b9f8457eb161b4e593451e/internal-consistency/style). Their original notices apply.
