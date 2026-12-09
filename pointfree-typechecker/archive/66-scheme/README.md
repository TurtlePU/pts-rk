# Archived 66-scheme pointfree typechecker

The [current checker](../../README.md) generates its rules from four telescopes. This edition preserves the original 66-scheme catalogue and its certificate format.


Alexander Kuklev, Pavel Sokolov and GPT6.2 Astra

The checker reads a closed postfix certificate and returns the annotated β-normal forms of its subject and inferred type. The paper introduces combinatory logic, works through a dependent application and explains the checker, its catalogue and its executable examples. [Paper](typechecker.pdf) · [Numbered source PDF](typechecker.listing.pdf) · [Literate Kotlin source](typechecker.lkt) · [WebAssembly source](typechecker.wat) · [Build and test files](etc/)

The Kotlin checker and its 66-scheme axiom table occupy 178 non-empty lines. The magnifier beside a listing opens its aligned WebAssembly translation in Appendix I. **Back to listing** returns to the first line of the Kotlin code. The PDF embeds the manuscript, its LuaLaTeX preamble, the Kotlin checker, its helpers and the complete WAT module. The Markdown edition also has expandable comparisons.

## Construct a checked term

~~~literate-kotlin
@import pts-rk.pointfree.typechecker.*
@import collections.immutable.Default.*

@def main()
  val zero : Nat = 0
  val one : Nat = 1
  val u0 = u(zero)
  val p = Axioms.P ▸row(one) ▸instantiate(listOf(zero, zero))
  val identity = Axioms.I ▸row(one) ▸instantiate(listOf(zero))
  val j = p(u0)(identity(u0))
  check(j.term ▸eval = NormalTerm.Bind(Binder.Pi, u0.term ▸eval, NormalTerm.Head(zero)))
  check(j hasType u(one))
~~~

The first schemes for the Π-type combinator $P$ and identity $I$ give Π(X : 𝒰₀). X of type 𝒰₁. Constructing `Judgement(t, a)` checks that `a` belongs to a universe and that `t` has type `a`. For checked judgements, `f(x)` checks application, `j.term.eval()` gives the annotated β-normal form of the subject, and `j.type.eval()` gives that of its type.

The checker and its helpers share the Kotlin package `ptsrk.pointfree.typechecker`. A `Term` represents a universe, a neutral variable with its arguments, or a partially applied catalogue rule. Calling `term.eval()` at depth zero yields its `NormalTerm`. Typechecking is bidirectional. `term.inferTy()` infers a type for a universe, a neutral or a product. `term.checkTy(type)` checks against an expected type. For a lambda, it opens the body and the expected product with the same fresh variable. Both operations start in the empty context by default.

Literate Kotlin uses mathematical integers and naturals. The JVM helpers represent a natural by a nonnegative `BigInteger`. Literate Kotlin writes `0` at natural-number positions and uses `Nat` directly for list indices and slice bounds. The JVM projection emits `Nat.ZERO` for zero and widens a collection size when a natural is required. The memory available on the host for live operands, traversal and normal forms determines the size of terms the mathematical checker can handle.

## Read a certificate

`verify(input)` reads the pointfree postfix format once and returns a checked judgement. Use `file.inputStream().buffered().use(::verify)` for a file. The result remains usable after the input closes. Malformed certificates raise `IllegalArgumentException`.

| Opcode | Operation |
| --- | --- |
| 0 | Apply the preceding function to its argument |
| 1 | Introduce a universe with one rank field |
| 2–12, 13–19, 20–37, 38–67 | Introduce a scheme for the Π-type combinator, identity, constant or substitution, in catalogue order |

Each rank field ends with a zero byte. Its preceding bytes are big-endian bijective base-255 digits, with values 1–255. The empty digit sequence denotes zero. For example, ranks 255, 256 and 511 are `ff 00`, `01 01 00` and `02 01 00`. The complete certificate for the product above is `02 00 00 01 00 00 0d 00 01 00 00 00`. The JVM reader in [etc/helpers.kt](etc/helpers.kt) uses the JDK and constructs rank lists directly with Kotlin’s immutable collections library.

## Extract, build and test

The manuscript opens with `@module pts-rk.pointfree.typechecker` and the title in backticks. The next three directives give the repository URL (`@origin`), ordered author records (`@author`) and LuaLaTeX preamble (`@texstyle etc/preamble.tex`). The module declaration and ISO date share the line above the title, with space after the date for a seven-digit Git hash. An unmarked footnote links to the repository. The extractor drops the dash in the package name and imports, so Kotlin and Java see `ptsrk.pointfree.typechecker`. The preamble sets the page layout and fonts. The extractor also accepts a LuaLaTeX `.fmt` or an HTTP(S) URL for either file type. [Manuscript](typechecker.lkt) · [LuaLaTeX preamble](etc/preamble.tex)

Run these commands in `pointfree-typechecker/`. Extraction needs Python 3.10 or newer and Pygments. The PDF build also uses Pandoc, LuaLaTeX, latexmk and Biber. To reproduce this edition, select the published Literate Kotlin revision with `LITERATE_KOTLIN_DIR`.

~~~sh
export LITERATE_KOTLIN_DIR=$(mktemp -d)
git clone --quiet https://github.com/akuklev/Literate_Kotlin.git "$LITERATE_KOTLIN_DIR"
git -C "$LITERATE_KOTLIN_DIR" switch --detach 7823876efc6e986ab902c9922050683130bc0c63
~~~

From this directory, the following commands extract the Kotlin, run its tests, assemble the WAT and compare both checkers. The paper build also checks every comparison link and attachment and prints the highlighted manuscript. The manuscript uses at most 90 characters per line. The numbered A4 listing fits each source line on one row and reserves space for four-digit line numbers. Page breaks fall on blank lines and keep each heading with its opening paragraph or code block. The header gives the filename with its inclusive line range and the source revision. The footer links the repository at left and shows the page number at right. Run `python3 etc/literate.py --listing` to rebuild `typechecker.listing.pdf` beside the paper.

~~~sh
python3 etc/literate.py --extract etc/out
bash etc/check.sh
bash etc/check-wasm.sh
bash etc/build-paper.sh
texlua etc/extract-pdf.lua typechecker.pdf etc/recovered
~~~

To run just the WebAssembly checker, use WABT and Node.js.

~~~sh
mkdir -p etc/out
wat2wasm typechecker.wat -o etc/out/typechecker.wasm
wasm-validate etc/out/typechecker.wasm
node etc/verify.mjs etc/out/typechecker.wasm
~~~

Call `prepare(n)`, copy the certificate to the returned offset in the exported `memory`, then call `run()`. A zero result signals rejection. On success, the result and `size()` delimit the subject and type. Read the current `memory.buffer` after the call and copy the output before another check reuses it.

The manuscript imports exact, inclusive ranges from the aligned WAT module. For example, the readback comparison contains the following directive.

~~~text
%compiled[Wasm]
  %source[wat]{typechecker.wat:224-237}
~~~

The language selects the highlighter. The extractor merges overlapping references in source-line order and requires every line of the module to be covered. The Wasm checks cover 5,323 regression inputs, compare 5,277 certificates against Kotlin and check all 281 catalogue bytes. Section 7 discusses the fidelity of the Wasm translation. Appendix I places all 21 comparisons on one scrolling page the same width as the article. Its links take readers straight to a comparison or back to its Kotlin listing at their current zoom. Both columns are selectable and searchable.

To edit the checker, change the declarations in `typechecker.lkt`, run `PYTHONPATH="$LITERATE_KOTLIN_DIR" python3 -m literate_kotlin.cli --extract-only -o etc/out typechecker.lkt`, then copy `etc/out/typechecker.kt` to `etc/typechecker.kt`. The project commands compare this file byte for byte with a fresh official extraction.

The published Kotlin in [etc/typechecker.kt](etc/typechecker.kt) uses the proposed value types. For execution on the JVM, `etc/check.sh` asks the extractor for its `--jvm-records` translation. It represents singleton sums as enums, the term sums as sealed interfaces and their records as data classes. Each `example module` becomes an internal Kotlin class. A parameterless `example` runs as a concrete check. A parameterized `example` remains callable with arbitrary inputs. The two receiver-qualified `toString()` overrides in `CatalogueTest` translate to private printers in that class. Its string interpolations select the appropriate printer for each nested normal form. The shared import `collections.immutable.Default.*` supplies `List`, `listOf` and `map`. Arguments, contexts and rank parameters accept any immutable `List`, including a slice. Appending with `+` shares the existing elements. The script compiles the checker and helpers with the generated `runtime/LiterateImmutable.kt` and `kotlinx-collections-immutable-jvm` 0.4.0. [Value-type proposal](https://akuklev.github.io/kotlin/kotlin_purity.pdf) · [Immutable collections](https://github.com/Kotlin/kotlinx.collections.immutable/blob/v0.4.0/README.md)

The `variableIndex` example states a proof obligation over two nondeterministic `some_*` inputs. Assuming the level is below the depth, readback must produce the index `depth − 1 − level`. Section 5 derives this from `eval`. A concrete run checks one pair. QuickCheck can search generated pairs for counterexamples. A proof covers every pair satisfying the assumption, as in QuickProof. [QuickCheck](https://github.com/nick8325/quickcheck) · [QuickProof](https://www.genproof.com/quickproof)

The full run covers all 4,489 ordered rank-zero applications in both the checker and reader suites, plus a 35,651,573-byte certificate streamed directly from a generator with a 24 MiB heap. The kernel-only command runs the checker examples. Okio 3.16.0 computes the catalogue’s UTF-8 SHA-256 digest. Set `KOTLINC`, `JAVA_HOME` and `MAVEN_REPO_LOCAL` to override the defaults. [Okio ByteString](https://github.com/square/okio/blob/parent-3.16.0/okio/src/commonMain/kotlin/okio/ByteString.kt)

## Compare with the formal catalogue

The kernel suite regenerates 396 subject/type pairs and checks their digest. To replay the equations in Rocq 9.2, build the catalogue in the separate [formalization checkout](https://github.com/akuklev/pts-rk/tree/2990dd5527a4f6fad99f72a3fceb97a96f1209bd) with its pinned toolchain. From this directory, set `reference` to that checkout’s absolute path.

~~~sh
(cd "$reference" && PTSRK_DEV_BUILD_DIR="$reference/_build/pointfree-reference" \
    bash tools/check-rocq-dev.sh theories/CombinatoryLogic-rk/CatalogueFreshening.vo)
export PTSRK_ROCQ_THEORIES="$reference/_build/pointfree-reference/default/theories"
bash etc/check.sh --kernel-only
~~~

The catalogue example hashes the 396 goals in memory. A separate command in `etc/check.sh` writes the same goals to `KotlinCatalogue.v` in the printed build directory. The same reference libraries can check the 48-line catalogue-generation proof. Run this command in a scratch directory containing a copy of `CatalogueShapes.v`.

~~~sh
lib=$PTSRK_ROCQ_THEORIES
rocq compile -q -Q "$lib" PTSrk -Q "$lib/CombinatoryLogic-rk" PTSrk.Combinatory \
    -Q "$lib/Interpretation_of_R" Interpretation_of_R \
    -Q "$lib/NormalizationComplexity" PTSrk.NormalizationComplexity CatalogueShapes.v
~~~

Starting with the Π-type combinator $P$, identity $I$, constant $K$ and substitution $S$, the two closure rules reach all 66 catalogue shapes in 14 rounds. Rocq checks shape generation, row typing for arbitrary ranks and soundness. Agda proves that the pointfree and original systems derive the same closed judgements. [Shape generation](etc/CatalogueShapes.v) · [Rocq catalogue](https://github.com/akuklev/pts-rk/blob/2990dd5527a4f6fad99f72a3fceb97a96f1209bd/theories/CombinatoryLogic-rk/CatalogueHilbert.v) · [Agda equivalence](https://github.com/akuklev/pts-rk/blob/2990dd5527a4f6fad99f72a3fceb97a96f1209bd/theories/CombinatoryLogic-rk/agda/NativeLiteralCompleteness.agda)

The previous Rust and Wasm ports and the separate hand-compilation paper are preserved in Git commit `b1112aa27759` under `pointfree-typechecker/`.
