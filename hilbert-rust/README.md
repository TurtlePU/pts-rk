# Normalization and typechecking for Hilbert PTS-rk

Alexander Kuklev, Pavel Sokolov and GPT6

The paper follows the nine bytes for `I₀ U₀ U₇` through decoding, dependent application and readback to `U₇ : U₀`. It then explains all 127 lines of the Rust library, the 66-scheme axiom table and the complete test harness. The LaTeX/Markdown manuscript is the source of all three listings. [Paper (PDF)](Hilbert-PTS-rk.pdf) · [Manuscript](Hilbert-PTS-rk.tex)

## Extract and run

Run these commands in the directory containing this README. The checker uses the Rust standard library. The checks require Python 3, `rustc` and `rustdoc`. Rust 1.67.1 was used for this edition.

~~~sh
python3 tangle.py --out extracted
python3 tangle.py --check
bash check.sh
~~~

The files distributed beside the manuscript are its extracted copies. `check.sh` extracts fresh copies, compiles the library with warnings as errors, runs the documentation example and seven unit tests, and writes `HilbertExamples.v` in the build directory printed at startup. [Checker](hilbert.rs) · [Axiom table](hilbert.table) · [Tests and Rocq comparison generator](verify.rs)

To recover the same files from the PDF, save its three attachments in a PDF reader, or use the PDF reader bundled with TeX Live.

~~~sh
mkdir -p extracted
texlua pdf-sources.lua Hilbert-PTS-rk.pdf extracted
~~~

## Check the catalogue against Rocq

The generator expresses the Rust normal subject and inferred type in the original annotated PTS syntax. It covers each label at six rank assignments. To have Rocq check all 396 pairs, build `CatalogueHilbert.vo` in the reference development with its pinned Rocq 9.2 toolchain. From that checkout the following command builds the dependency. [Reference checkout](https://github.com/akuklev/pts-rk/tree/2990dd5527a4f6fad99f72a3fceb97a96f1209bd) · [Catalogue declarations](https://github.com/akuklev/pts-rk/blob/2990dd5527a4f6fad99f72a3fceb97a96f1209bd/theories/CombinatoryLogic-rk/CatalogueHilbert.v)

~~~sh
PTSRK_DEV_BUILD_DIR="$PWD/_build/hilbert-reference" \
    bash tools/check-rocq-dev.sh theories/CombinatoryLogic-rk/CatalogueHilbert.vo
~~~

Then run the following from this directory, supplying the absolute path to that checkout. Set `ROCQ` if the matching `rocq` executable is outside your `PATH`.

~~~sh
HILBERT_ROCQ_THEORIES=/path/to/reference/_build/hilbert-reference/default/theories \
    bash check.sh
~~~

## Rebuild the PDF

Run `bash build-paper.sh` with Python 3, TeX Live (LuaLaTeX, `texlua` and `latexmk`), Libertinus Serif, Latin Modern Math and DejaVu Sans Mono. The script typesets the manuscript, extracts the three PDF attachments, and compares each with the corresponding manuscript listing before installing the PDF.

The build uses the project's LaTeX/Markdown runtime from `../latex` when present. In a standalone checkout it downloads the eight runtime files with `curl` from the pinned revision. For an offline build, set `HILBERT_MARKDOWN_DIR` to a local copy of that revision's `latex` directory. [Runtime and provenance](https://github.com/akuklev/pts-rk/tree/a96529e73f31e20c97e795678aee1b252a1a7e5f/latex)
