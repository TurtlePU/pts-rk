# Typechecker for pointfree PTSrk

Alexander Kuklev, Pavel Sokolov and GPT6

Each edition checks the same postfix certificates and returns the annotated β-normal forms of the subject and its inferred type. The papers introduce combinatory logic, work through a dependent application and explain the complete checker, catalogue and tests.

| Edition | Paper | Source |
| --- | --- | --- |
| Literate Kotlin | [Typechecker for pointfree PTSrk](Typechecker-for-pointfree-PTSrk.pdf) | [Literate manuscript](Typechecker.lkt) · [Checker and unit tests](Typechecker.kt) · [Binary reader](Helpers.kt) |
| Rust | [Typechecker for pointfree PTSrk in Rust](Rust-port/Typechecker-for-pointfree-PTSrk-in-Rust.pdf) | [Rust port and build instructions](Rust-port/README.md) |
| WebAssembly | [Typechecker for pointfree PTSrk in WebAssembly](wasm-port/Typechecker-for-pointfree-PTSrk-in-WebAssembly.pdf) | [Handwritten WAT, tests and measurements](wasm-port/README.md) |
| Literate Kotlin to WebAssembly | [Hand-compiling the pointfree PTSrk typechecker](wasm-from-kotlin/HandCompile.pdf) | [Paired source listings](wasm-from-kotlin/HandCompile.lkt) · [Extracted WAT and comparison tests](wasm-from-kotlin/README.md) |

The Kotlin checker and its 66-scheme axiom table occupy 167 non-empty lines. The PDF embeds the literate manuscript, the extracted checker and the helpers.

## Construct a checked term

~~~literate-kotlin
@import ptsrk.pointfree.*
@import collections.immutable.Default.*

@def main()
  val zero : Nat = 0
  val u = universe(zero)
  val product  = catalogue[0] ▸instantiate(listOf(zero, zero))
  val identity = catalogue[11] ▸instantiate(listOf(zero))
  val j = product(u)(identity(u))
  check(j.term ▸eval == NormalTerm.Bind(Binder.Pi, u.term ▸eval, NormalTerm.Head(zero)))
  check(j hasType universe(zero + 1))
~~~

The first product and identity schemes give Π(X : U₀). X of type U₁. Constructing `Judgement(t, a)` checks that `a` belongs to a universe and that `t` has type `a`. For checked judgements, `f(x)` checks application, `j.term.eval()` gives the annotated β-normal form of the subject, and `j.type.eval()` gives that of its type.

The checker and its helpers share `ptsrk.pointfree`. A `Term` represents a universe, a neutral variable or a spine. Calling `term.eval()` at depth zero gives a `NormalTerm`. For example, `Term.Sort(rank).eval()` returns `NormalTerm.Sort(rank)`. Both `term.inferTy()` and `term.checkTy(type)` start in the empty context. A lambda is checked against its expected product type.

Literate Kotlin uses mathematical integers and naturals. The JVM helpers represent a natural by a nonnegative `BigInteger`. Literate Kotlin writes `0` at natural-number positions and uses collection sizes directly. The JVM projection emits `Nat.ZERO` for zero and widens a collection size when a natural is required. The memory available on the host for live operands, traversal and normal forms determines the size of terms the mathematical checker can handle. The paper discusses the JVM, Kotlin/Native and Kotlin/Wasm targets. [Kotlin/Native](https://kotlinlang.org/docs/native-overview.html) · [Kotlin/Wasm](https://kotlinlang.org/docs/wasm-overview.html)

## Read a certificate

`verify(input)` reads the pointfree postfix format once and returns a checked judgement. Use `file.inputStream().buffered().use(::verify)` for a file. The result remains usable after the input closes. Malformed certificates raise `IllegalArgumentException`.

| Opcode | Operation |
| --- | --- |
| 0 | Apply the preceding function to its argument |
| 1 | Introduce a universe with one rank field |
| 2–12, 13–19, 20–37, 38–67 | Introduce a product, identity, constant or substitution scheme, in catalogue order |

Each rank field ends with a zero byte. Its preceding bytes are big-endian bijective base-255 digits, with values 1–255. The empty digit sequence denotes zero. For example, ranks 255, 256 and 511 are `ff 00`, `01 01 00` and `02 01 00`. The complete certificate for the product above is `02 00 00 01 00 00 0d 00 01 00 00 00`. The JVM reader uses the JDK and constructs rank lists directly with Kotlin’s immutable collections library.

## Extract, build and test

Run these commands in `pointfree-typechecker/`. Extraction needs Python 3.10 or newer and Pygments. The PDF build also uses Pandoc, LuaLaTeX, latexmk and Biber. A checkout of Literate Kotlin with the value-type, immutable-collection, natural-number and trailing-string extensions can be selected with `LITERATE_KOTLIN_DIR`. To reproduce this edition from a fresh public checkout, apply the included extractor changes once.

~~~sh
export LITERATE_KOTLIN_DIR=$(mktemp -d)
git clone --quiet https://github.com/akuklev/Literate_Kotlin.git "$LITERATE_KOTLIN_DIR"
git -C "$LITERATE_KOTLIN_DIR" switch --detach 2aa53a12b82c6f8e221609351bd1a46fa235a827
git -C "$LITERATE_KOTLIN_DIR" apply "$PWD/literate-kotlin.patch"
~~~

The following commands extract the Kotlin files, run the tests and build the LaTeX and PDF editions.

~~~sh
python3 literate.py --extract out
python3 literate.py --count
bash check.sh
bash check.sh --kernel-only
bash build-paper.sh
texlua extract-pdf.lua Typechecker-for-pointfree-PTSrk.pdf out
~~~

To edit the checker, change the declarations in `Typechecker.lkt`, run `PYTHONPATH="$LITERATE_KOTLIN_DIR" python3 -m literate_kotlin.cli --extract-only -o out Typechecker.lkt`, then copy `out/Typechecker.kt` to `Typechecker.kt`. The project commands compare this file byte for byte with a fresh official extraction. The abstract counts non-empty lines through the end of the catalogue, including the package and production imports. It excludes the test import, fixtures and tests.

The published `Typechecker.kt` uses the proposed value types. For execution on the JVM, `check.sh` asks the extractor for its `--jvm-records` translation. It represents singleton sums as enums, the term sums as sealed interfaces and their records as data classes. The shared import `collections.immutable.Default.*` supplies `List`, `listOf` and `map`. Arguments, contexts and rank parameters accept any immutable `List`, including a slice. Appending with `+` shares the existing elements. The script compiles the checker and helpers with the generated `runtime/LiterateImmutable.kt` and `kotlinx-collections-immutable-jvm` 0.4.0. [Value-type proposal](https://akuklev.github.io/kotlin/kotlin_purity.pdf) · [Immutable collections](https://github.com/Kotlin/kotlinx.collections.immutable/blob/v0.4.0/README.md)

The full run covers all 4,489 ordered rank-zero applications in both the checker and reader suites, plus a 35,651,573-byte certificate with a 24 MiB heap. The kernel-only command runs the checker suite. The scripts use the compiler’s `kotlin-test` and JUnit adapter, JUnit 4.13.2 and Hamcrest Core 1.3. Set `KOTLINC`, `JAVA_HOME` and `MAVEN_REPO_LOCAL` to override the defaults. [Kotlin test library](https://kotlinlang.org/api/core/kotlin-test/)

## Compare with the formal catalogue

The kernel suite regenerates 396 subject/type pairs and checks their digest. To replay the equations in Rocq 9.2, build the catalogue in the separate [formalization checkout](https://github.com/akuklev/pts-rk/tree/2990dd5527a4f6fad99f72a3fceb97a96f1209bd) with its pinned toolchain. From this directory, set `reference` to that checkout’s absolute path.

~~~sh
(cd "$reference" && PTSRK_DEV_BUILD_DIR="$reference/_build/pointfree-reference" \
    bash tools/check-rocq-dev.sh theories/CombinatoryLogic-rk/CatalogueFreshening.vo)
export PTSRK_ROCQ_THEORIES="$reference/_build/pointfree-reference/default/theories"
bash check.sh --kernel-only
~~~

The check prints the directory containing `KotlinCatalogue.v`. The same reference libraries can check the 48-line catalogue-generation proof. Run this command in a scratch directory containing a copy of `CatalogueShapes.v`.

~~~sh
lib=$PTSRK_ROCQ_THEORIES
rocq compile -q -Q "$lib" PTSrk -Q "$lib/CombinatoryLogic-rk" PTSrk.Combinatory \
    -Q "$lib/Interpretation_of_R" Interpretation_of_R \
    -Q "$lib/NormalizationComplexity" PTSrk.NormalizationComplexity CatalogueShapes.v
~~~

Starting with $P$, $I$, $K$ and $S$, the two closure rules reach all 66 catalogue shapes in 14 rounds. Rocq checks shape generation, row typing for arbitrary ranks and soundness. Agda proves that the pointfree and original systems derive the same closed judgements. [Shape generation](CatalogueShapes.v) · [Rocq catalogue](https://github.com/akuklev/pts-rk/blob/2990dd5527a4f6fad99f72a3fceb97a96f1209bd/theories/CombinatoryLogic-rk/CatalogueHilbert.v) · [Agda equivalence](https://github.com/akuklev/pts-rk/blob/2990dd5527a4f6fad99f72a3fceb97a96f1209bd/theories/CombinatoryLogic-rk/agda/NativeLiteralCompleteness.agda)
