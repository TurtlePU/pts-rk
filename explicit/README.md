# Explicit PTS-rk

This subproject contains the 12 December 2026 research note on PTS-rk certificates with explicit β-conversion steps, its typesetting tools and executable checks for the algorithms in the paper.

**[Read the paper](Explicit_PTSrk.pdf)** · [Source](Explicit_PTSrk.tex) · [Rocq coverage and verification](../theories/ExplicitPTS/README.md) · [Development handoff](HANDOFF.md)

The main paper gives the sequential word-RAM bound and the linear parallel time bound for a serial bit stream on an interaction net and a CREW PRAM. The [MM0 translator](https://github.com/akuklev/pts-rk/blob/f7ec78ab059b29f18bfaba18fcb83f3222dd98d3/mm0-compiler/explicit/release-proof.md) bounds the size of the certificate and of its longest statement linearly in the corresponding MM0 sizes. The **[extended version](Explicit-PTS-rk-extended.pdf)** also treats standalone tree certificates, a polylogarithmic-span PRAM algorithm, two word-input interfaces for interaction nets, and the signal-propagation layout. [Extended source](Explicit-PTS-rk-extended.tex)

## Build and verify

From the repository root, run the following command. The Markdown parser and style files are included, so the build works offline once the dependencies below are installed.

```sh
make -C explicit verify
```

This runs the example checks, rebuilds the main PDF, checks its final LaTeX log, and checks the Rocq links in both editions. The commands below run from the `explicit/` directory.

| Task | Command | Dependencies |
|---|---|---|
| Compile and kernel-check the Rocq proofs | `make rocq` | Git and the [pinned Rocq toolchain](../theories/ExplicitPTS/README.md#reproduce-the-checks) |
| Run algorithm checks only | `make test` or `python3 check_examples.py` | Python 3, standard library only |
| Parse the source and build the PDF | `make pdf` | Python 3, Bash, Make and TeX Live |
| Rebuild the extended edition from its preserved source | `make pdf-extended` | Same as `make pdf` |
| Inspect the final typesetting log | Open `_build/Explicit_PTSrk.log` | A completed build |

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
| [Explicit_PTSrk.tex](Explicit_PTSrk.tex) | Editable LaTeX.md manuscript, including title block, abstract, proofs and table |
| [bibliography.bib](bibliography.bib) | BibTeX entries for natbib author–year citations with plainnat |
| [tex/](tex/) | Preamble, disclosure layout and the [outlined Rocq badge used for Astra formalizations in PTS-rk](tex/rocq-badge.pdf) |
| [check_examples.py](check_examples.py) | Deterministic tests of substitution, input handling, layout and routing |
| [check_source.lua](check_source.lua) | Runs the bundled Markdown parser and checks labels, displays, proofs and citation keys |
| [build.py](build.py) | Translates the manuscript’s LaTeX.md subset, then runs XeLaTeX and BibTeX |
| [tools/build-paper.sh](tools/build-paper.sh) | TeX setup, parser check, portable build and final log checks |
| `markdown.cls`, `markdown.sty`, [markdown/](markdown/) | Bundled native Markdown toolchain |

## Optional native build

The portable renderer handles the subset used in this paper. For changes to Markdown syntax, check both the parser and the portable renderer. A full native build also needs LuaLaTeX, latexmk, luacode and lt3luabridge. In a separate working copy, run

```sh
latexmk -lualatex -interaction=nonstopmode -halt-on-error Explicit_PTSrk.tex
```

Both the portable XeLaTeX and native LuaLaTeX builds render the linked Rocq badges. To check the artwork and declaration links in either PDF, run `texlua tools/check-rocq-links.lua` in the paper directory after building.

## Provenance

The [PTS-rk source](https://github.com/akuklev/pts-rk/blob/main/latex/PTS-rk.tex) supplies the article style. The [internal consistency manuscript](https://github.com/akuklev/pts-rk/blob/e6b63fe9a61b97e7a4b9f8457eb161b4e593451e/internal-consistency/internal-consisteny.tex) supplies the header design and author order. The bundled Markdown files come from its [style directory](https://github.com/akuklev/pts-rk/tree/e6b63fe9a61b97e7a4b9f8457eb161b4e593451e/internal-consistency/style). Their original notices apply.

## Sequential checker and elaborator

| Program | Literate source | Typeset listing | Standalone Wasm |
|---|---|---|---|
| Check a closed explicit certificate | [checker.lkt](checker.lkt) | [checker.pdf](checker.pdf) | [checker.wasm](bin/checker.wasm) |
| Elaborate a normsubst judgment | [elaborator.lkt](elaborator.lkt) | [elaborator.pdf](elaborator.pdf) | [elaborator.wasm](bin/elaborator.wasm) |

With Node.js, run these commands from this directory. The binary modules are included.

```sh
node tools/run.mjs elaborate < examples/consistency.bin | node tools/run.mjs check
node tools/run.mjs elaborate < examples/consistency.bin > /tmp/consistency.xpr
cmp /tmp/consistency.xpr examples/consistency.xpr
node tools/run.mjs check < examples/consistency.xpr
make benchmark
```

The checker reads one certificate from stdin through EOF. Both programs use the `Term` datatype in `pts-rk.explicit`. The elaborator reads the normsubst subject and its claimed classifier with `Term.readNative(s)`. The checker reads XPR7 terms with `Term.read(s)`. Proof annotations and reduction steps refer directly to the shared terms. The command line supplies stdout to `Typechecker(out)`. A caller can use `Typechecker()` to typecheck without emitting a certificate. With a stream, the elaborator writes proof instructions as `deriveBinder` and `Term.App.deriveApp` check their children. Each judgment retains the normal subject, its normal and written types, and, when output is enabled, the constructed proof. Calling `Proof.write()` on that proof writes the full postfix tree. The streaming derivation passes `childrenWritten: true` when it joins premises already on stdout. After checking the subject, the elaborator reads the claimed classifier. The end-of-proof instruction and final classifier are written after the claim and input EOF are checked. A late rejection leaves an incomplete certificate; the exit status reports failure. Normalizing substitution computes the normal subject and type, while explicit reduction paths connect their written types when a cast is needed. On the JVM, `Term.read(s)`, `Path.read(s)` and `Proof.read(s)` each consume one value of their respective type from a `DataInputStream`. In XPR7 the checker reads the proof first, then its classifier. A producer can append a cast after discovering that the inferred type differs from the claimed type. `Checker.verifyAndRegisterEntry` checks the decoded values and registers the statement on success. A caller with an in-memory proof can invoke the same verifier directly. Ranks, de Bruijn indices, global indices, and reduction marks have type `Nat`. The elaborator emits the checker’s `Proof` opcodes directly. Applications carry their domain and codomain, and casts carry both reduction paths. The Wasm checker stores terms in linear memory. The parameterless companion method `Checker.checkStdIn()`, marked `@Main`, is the JVM entry point. It returns after verifying the declared entries and EOF. Validation and I/O exceptions propagate to its caller. The combined JAR dispatches `check` and `elaborate` to those same mains. The Wasm checker refills one input page from stdin.

The 1,360-byte input contains the 641-byte annotated subject and the 719-byte classifier of the published consistency witness, both re-encoded with canonical Nat fields for ranks and indices. Its SHA-256 is `2e708a02bb81c4ca80b1e2dd6d7acd55006f166b09f3138221f917b9290c1e17`. The two elaborators emit the same 9,289 bytes, SHA-256 `46fe3b3624a3a20b931ba7e49b6887698bd5643368f5919dbaac99e5cdcf0a96`. The tests independently read the decorations and reproduce both input trees. See the [binary format and module interface](FORMAT.md) and [benchmark samples](examples/benchmark.json).

The extended edition records the XPR5 implementation. For the current XPR7 sources, the checker has 370 nonempty lines of extracted Kotlin and 609 of WAT, assembling to 3,299 bytes. The elaborator has 328 and 524 lines respectively, assembling to 3,395 bytes.

### Rebuild and compare the implementations

Use JDK 25, Kotlin/JVM 2.4.0, WABT 1.0.39, Node.js and [Literate Kotlin](https://github.com/akuklev/Literate_Kotlin) revision `1ab64148532da64ead6a1073c0f5444ddd1ddc08` with its Python dependencies. Set `LITERATE_KOTLIN_DIR` to its checkout and `KOTLINC` if the compiler is outside PATH. The build recognizes the opening `package pts-rk.explicit` line and supplies the directive marker required by the pinned Literate Kotlin frontend. Indented member declarations continue the enclosing class across prose breaks. The PDF preserves their indentation, and the build supplies class delimiters during JVM extraction. The local JVM projection derives each constructor enum (such as `Term::tags`) and each value’s `::tag` from the datatype declaration in source order. Rebuilding the listings also requires Pandoc, LuaLaTeX, Pygments and the fonts specified in [the preamble](tools/module-preamble.tex).

```sh
make kernel-test
make kernel-pdfs
java -jar _build/kernels/kernels.jar check < examples/consistency.xpr
java -jar _build/kernels/kernels.jar elaborate < examples/consistency.bin > /tmp/jvm.xpr
java -cp _build/kernels/kernels.jar ptsrk.explicit.Typechecker < examples/consistency.bin |
  java -cp _build/kernels/kernels.jar ptsrk.explicit.Checker
```

The tests check both implementations, the compact theorem-reference rules, conversion paths, binder scope, 64-bit ranks and adjacent values above 2⁵³ and rejection of malformed files. To compare the ordinary inputs with the original checker as well, set `NORM_CHECKER_WASM` to the absolute path of a module assembled from `normsubst-typechecker/typechecker.wat` before running `make kernel-test`. The PDFs' build checks every Kotlin–Wasm link in both directions and checks that all linked WAT ranges reproduce the standalone sources byte for byte.
