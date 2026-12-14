# Typechecker for pointfree PTSrk

This directory contains a bidirectional checker for closed pointfree PTSrk
certificates. Four typed telescopes and a choice of body, result type or
universe prefix determine its 49 primitive schemes. The two normalization
results are the annotated subject and its type. [Paper](typechecker.pdf) ·
[Numbered listing](typechecker.listing.pdf) · [Literate Kotlin](typechecker.lkt) ·
[WebAssembly text](typechecker.wat) · [Compiled module](typechecker.wasm)

## Comparison with the 66-scheme checker

| Production measure | Telescope checker | 66-scheme checker |
| --- | ---: | ---: |
| Primitive schemes | 49 | 66 |
| Literate Kotlin lines in the paper | 178 | 145 |
| Literate Kotlin lines excluding the reader | 136 | 145 |
| Extracted Kotlin lines in the paper | 222 | 178 |
| Kotlin lines including the reader functions | 222 | 207 |
| WAT lines | 424 | 354 |
| Assembled Wasm, bytes | 3,207 | 2,883 |
| Of those bytes, domain and scheme tables | 41 | 281 |

Code counts omit blank lines, examples, test imports and JVM support for predefined
types. They include the module declaration and production imports. The telescope
edition includes its 42-line reader in the literate source. The 66-scheme edition
defines 29 lines of reader functions in its helpers. The WAT totals include
comment-only lines. The telescope count includes the exported Rocq printers.
Both modules were assembled with WABT 1.0.39 and default options.
[66-scheme checker](https://github.com/akuklev/pts-rk/blob/64f994f244d57f1be7ad0d3ea324430fe95e4683/pointfree-typechecker/archive/66-scheme/README.md) · [Reader functions](https://github.com/akuklev/pts-rk/blob/64f994f244d57f1be7ad0d3ea324430fe95e4683/pointfree-typechecker/archive/66-scheme/etc/helpers.kt#L35)

| Exposition | Telescope checker | 66-scheme checker |
| --- | ---: | ---: |
| Main text, words | 2,615 | 2,986 |
| Sections 1–4 (included in main text) | 2,399 | 2,214 |
| Wasm appendix commentary, words | 770 | 1,388 |
| Main text and appendix commentary, words | 3,385 | 4,374 |
| PDF pages including references and the scrolling appendix | 12 | 14 |

The main text includes the abstract, headings, tables, footnotes and prose around
the examples. The word count treats inline code spans as one word and omits formulas,
citations, code listings, metadata and the bibliography. The telescope edition uses
185 more words in §§1–4, where it derives the 49 shapes. Its main text is 371 words
shorter overall, and its Wasm commentary is 618 words shorter.
The comparison uses the reference edition pinned in `tools/pointfree-reference.sh`.
Run `python3 etc/build.py prose` to reproduce the word counts for both papers.

## Certificate format

Byte 0 applies the function below the top argument. Byte 1 reads a rank and
introduces a universe. A scheme byte has the bits `ff ppp eee`. The two family
bits select the Π-type combinator $P$, identity $I$, constant $K$ or substitution $S$.
Prefix selector 0 requests its implementation, 7 requests its result type,
and 1 through 6 request a universe-ended prefix of that length. The bottom three bits give
the number of leading lambdas. The checker validates the combination and then
reads each rank using the [canonical Nat format](https://github.com/akuklev/pts-rk/blob/cbeaf2610556ef556986fff29a5332fbac9e1cdd/explicit/FORMAT.md#nat-fields). All the
allowed choices and rank counts are in the [literate source](typechecker.lkt).

For example, `42 00 01 00 00 01 07 00` checks the identity applied to
the universe of rank zero and then to the universe of rank seven. The output
bytes `00 07 00 00` represent the judgement 𝒰₇ : 𝒰₀. To run it in Node
from this directory use

```sh
node --input-type=module <<'JS'
import { readFile } from "node:fs/promises";
const { instance } = await WebAssembly.instantiate(await readFile("typechecker.wasm"));
const { memory, prepare, run, size } = instance.exports;
const input = Buffer.from("4200010000010700", "hex");
const start = prepare(input.length) >>> 0;
new Uint8Array(memory.buffer, start, input.length).set(input);
const result = run() >>> 0;
if (!result) throw Error("Rejected certificate");
console.log(Buffer.from(memory.buffer, result, size() >>> 0).toString("hex"));
JS
```

The checker's Wasm ABI exports `memory`, `prepare`, `run` and `size`. A malformed
or ill-typed input returns address and length zero. The normal-form output
encoding is shared with the current normsubst checker. The telescope checker uses its own
input instruction format. [Wasm source](typechecker.wat)

## Reproduction

Use Python 3, Literate Kotlin, Kotlin/JVM, JDK 17 or newer, WABT and Node 20
or newer. For the PDFs, use the repository's LuaLaTeX, Pandoc, Biber and
Pygments setup. The build looks for Literate Kotlin in `~/air/Literate_Kotlin`
or `LITERATE_KOTLIN_DIR`. The class, bibliography and appendix layout are in `etc/`. The scripts accept `KOTLINC`, `JAVA_HOME` and
`MAVEN_REPO_LOCAL`. [Paper resources](etc/)

```sh
python3 etc/build.py measure
python3 etc/build.py paper
bash etc/check.sh
```

`python3 etc/build.py extract DIR` writes the idealized Kotlin and recovers
the complete WAT from the appendix. `python3 etc/build.py jvm DIR` emits the
stock Kotlin projection. The paper embeds both literate sources (the manuscript
and aligned WAT), the extracted Kotlin, the JVM helpers and its preamble.

The catalogue example generates all 66 reference shapes from four seeds and
compares its retained set with all possible instruction bytes. The differential
suite checks both normal forms for each of the 66 reference schemes at seven
rank assignments, including a rank above 2⁶⁰, and all 4,489 ordered rank-zero
applications. It exercises dependent substitution, conversion, malformed
streams and all 256 first bytes at six arities. Across 6,582 distinct inputs,
both backends agreed on 578 acceptances and 6,004 rejections.
The Rocq equivalence theorem concerns the mathematical catalogues. [Test driver](etc/compare.mjs) · [Rocq theorem](https://github.com/akuklev/pts-rk/blob/64f994f244d57f1be7ad0d3ea324430fe95e4683/theories/CombinatoryLogic-rk/CatalogueProductCompression.v)

For a checked judgement `j`, `j.term.toString()` and `j.type.toString()` print the same Rocq syntax as
`NormalTerm.toString()`. Import `PTSrk.Syntax` and declare
`Local Notation "'𝒰' r" := (Syntax.𝓤 r) (at level 1).` to read the universe alias.
The test prints all 396 catalogue goals and checks the original UTF-8 digest. To replay
those goals, set `PTSRK_ROCQ_THEORIES` to the compiled `theories/` of the
[formalization](https://github.com/akuklev/pts-rk/tree/2990dd5527a4f6fad99f72a3fceb97a96f1209bd)
and run `bash etc/check.sh`. `ROCQ` selects the Rocq executable.
