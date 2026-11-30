# Typechecker for pointfree PTSrk in Rust

Alexander Kuklev, Pavel Sokolov and GPT6

The paper follows the nine-byte certificate for `I₀ U₀ U₇` through dependent application to `U₇ : U₀`. It explains the 127-line checker, the 116-line axiom table and seven unit tests. All three files can be extracted from the manuscript or its PDF attachments. [Paper (PDF)](Typechecker-for-pointfree-PTSrk-in-Rust.pdf) · [LaTeX–Markdown manuscript](Typechecker-for-pointfree-PTSrk-in-Rust.tex) · [All editions](../README.md)

## Extract and run

Run the following in `Rust-port/` with Python 3, `rustc` and `rustdoc`. The checker uses the standard library.

~~~sh
python3 tangle.py --out extracted
bash check.sh
~~~

The driver extracts the code afresh, checks it against the published files, compiles it with warnings as errors, runs the documentation example and the unit tests, and writes `HilbertExamples.v` in the directory printed at startup. Each of its 396 goals compares the actual normal subject and inferred type with the formal catalogue at one rank assignment. Set `HILBERT_ROCQ_THEORIES` to the reference theories directory and `ROCQ` to its compiler to check the equations. [Checker](hilbert.rs) · [Axiom table](hilbert.table) · [Tests and equation generator](verify.rs) · [Reference build](../README.md#compare-with-the-formal-catalogue)

## Rebuild the PDF

~~~sh
bash build-paper.sh
mkdir -p extracted
texlua ../extract-pdf.lua Typechecker-for-pointfree-PTSrk-in-Rust.pdf extracted rust
~~~

The build uses Python 3, Pygments, LuaLaTeX, latexmk, Biber, Libertinus Serif, Latin Modern Math and DejaVu Sans Mono. It checks the bibliography links and compares every PDF attachment with its extracted source. The script uses the repository’s Markdown–TeX runtime when available and otherwise downloads the eight runtime files from the pinned revision. Set `HILBERT_MARKDOWN_DIR` to a local copy of that revision’s `latex/` directory for an offline build. The WebAssembly paper uses the same typesetting tools. [Pinned runtime](https://github.com/akuklev/pts-rk/tree/a96529e73f31e20c97e795678aee1b252a1a7e5f/latex) · [WebAssembly edition](../wasm-port/README.md)
