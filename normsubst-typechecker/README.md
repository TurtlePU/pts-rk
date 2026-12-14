# Typechecking PTSrk by normalizing substitution

Alexander Kuklev, Pavel Sokolov and GPT6.2 Astra

This checker reads annotated PTSrk terms with variables, applications, lambdas, dependent products and universes. It infers a type and returns the β-normal forms of both the subject and its type. The kernel occupies 80 non-empty lines of Kotlin. Its 235 non-empty lines of WebAssembly text (253 lines in total) assemble to 1,735 bytes with WABT 1.0.39. [Paper](typechecker.pdf) · [Numbered listing](typechecker.listing.pdf) · [Literate Kotlin](typechecker.lkt) · [WebAssembly](typechecker.wat)

## A dependent identity

In Literate Kotlin, `v(0)` denotes the nearest binder. Applying the polymorphic identity to `𝒰₀` specializes its inner binder to that type. Applying the result to `𝒰₇` returns `𝒰₇`, whose type is `𝒰₀`.

~~~literate-kotlin
val id = lam(u(0), lam(v(0), v(0)))
val j  = id(u(0))(u(7)) ▸derive
assertEquals(Judgement(NormalTerm.Sort(7), NormalTerm.Sort(0)), j)
assertTrue(id(u(0))(u(7)) ▸checkTy(u(0)))
~~~

`derive()` starts in the empty context. A successful judgement contains two annotated normal forms. `eval()` projects the subject. `checkTy(A)` checks that `A` inhabits a universe and compares it with the inferred type. Ill-typed input to the Kotlin checker raises `IllegalArgumentException`. The inference worker also accepts a well-formed open context, with each declaration’s normalized domain expressed in its outer context.

Weakening and hereditary substitution use the same traversal of a normal term. Entering a binder raises the variable cutoff in its body and leaves the annotation in the outer scope. Weakening shifts free indices. Substitution replaces the target variable, lifts the replacement past intervening binders, and lowers outer indices by one. Applying the variable’s operands to the result contracts any newly exposed β-redex. The checker uses the same substitution to open the codomain of a dependent application. Structural equality of the resulting normal forms includes binder annotations. [Literate implementation](typechecker.lkt) · [Original typing rules](https://github.com/akuklev/pts-rk/blob/2990dd5527a4f6fad99f72a3fceb97a96f1209bd/theories/Typing.v) · [Rank rules](../theories/Ranks.v)

## Run the examples

Run these commands from `normsubst-typechecker/`.

~~~sh
bash etc/check.sh --kernel-only
bash etc/check.sh
bash etc/check-wasm.sh
~~~

The first command compiles the JVM checker and runs its kernel and binary-reader tests. The second also builds the archived 66-scheme pointfree reference and runs the differential unit test. The third assembles all three Wasm modules and checks the same cases against the telescope checker as well. Each command prints its temporary build directory. The kernel and its Wasm implementation can be built independently. The reference is needed for the differential suites. [Kernel examples](typechecker.lkt) · [Reader tests](etc/helpers.kt) · [Kotlin comparison](etc/Compare.kt) · [Wasm comparison](etc/compare.mjs)

The shared extractor needs Python 3.10+ and Pygments. The scripts use an installed `literate_kotlin` package, `~/air/Literate_Kotlin` or the checkout selected by `LITERATE_KOTLIN_DIR`. The tested tool revision is `7823876`. The JVM build uses a Kotlin compiler, a JDK, and released versions of Kotlin’s immutable collections, Okio and the Kotlin test dependencies. It reads the local Maven cache first. Set `KOTLINC`, `JAVA_HOME` or `MAVEN_REPO_LOCAL` to override their defaults. `POINTFREE_DIR` defaults to the sibling `pointfree-typechecker`. For separate checkouts, point it to the directory containing the telescope checker and its `archive/66-scheme` subdirectory. [Pointfree checker and archive](https://github.com/akuklev/pts-rk/tree/pointfree-typechecker/pointfree-typechecker) · [Extractor revision](https://github.com/akuklev/Literate_Kotlin/tree/7823876efc6e986ab902c9922050683130bc0c63)

### What the comparison measures

For each common input, the generator builds an ordinary annotated term and a postfix pointfree certificate. The catalogue supplies the test generator with the rank arities, telescopes and binder shapes. The generator expands these into raw de Bruijn syntax and retains the original application tree. Each kernel computes acceptance, the normal subject and the normal classifier independently. Only the complete answers are compared.

| Cases | Coverage |
| --- | --- |
| Catalogue schemes | All 66 rows at nine rotations of ranks, including 255, 256, 65,280, 65,281 and a rank greater than 2⁶⁰ |
| Applications | All 67 × 67 atom pairs at zero ranks and again at mixed ranks. Every accepted zero-rank pair receives all 67 possible next operands |
| Dependent computation | Partial and full applications of `P`, `I`, `K` and dependent `S`, β-redexes in annotations, distinct η-short and η-expanded results |
| Claimed types | Each accepted term with its reported type and a different type, plus a matrix of independently constructed subjects and candidate classifiers |
| Direct syntax and wire errors | Capture and shadowing, dependent lookup, both product-rank branches, ill-typed discarded arguments, free indices, unknown tags, truncation, trailing bytes and Wasm memory growth |

The substitution and archived pointfree Kotlin kernels and all three WebAssembly modules agree on 13,147 term cases. They accept 807 and reject 12,340. They also agree on 5,256 independently paired subjects and candidate types. The substitution checker additionally tests each accepted term against its inferred type and a different type, for 1,614 further checks.

Set `PTSRK_ROCQ_THEORIES` to the compiled `theories/` from the [formalization checkout](https://github.com/akuklev/pts-rk/tree/2990dd5527a4f6fad99f72a3fceb97a96f1209bd) to replay the identity, rank-mismatch and capture examples in Rocq as part of `check.sh`. The rank-mismatch proof covers every positive specialization rank and every universe supplied as an argument. [Rocq examples](etc/KernelExamples.v)

## Binary interface

Input is one closed term in prefix order. A successful output is the normal subject followed immediately by the normal classifier. The output uses the same rank fields as the input. The differential tests translate the archived pointfree checker’s base-255 ranks before comparing its normal forms byte for byte.

| Tag | Payload |
| --- | --- |
| `00` | Universe rank as a canonical big-endian Nat |
| `01` | Variable index in the same Nat format |
| `02` | Function term, then argument term |
| `03` | Lambda annotation, then body |
| `04` | Product domain, then codomain |

At byte positions 1, 2, 4, 8, …, a high bit of one extends the field to the next power of two. All remaining bits carry the magnitude. Zero through 127 take one byte. [Boundary examples](https://github.com/akuklev/pts-rk/blob/cbeaf2610556ef556986fff29a5332fbac9e1cdd/explicit/FORMAT.md#nat-fields)

For example, `02 03 00 00 01 00 00 07` encodes `(λX:𝒰₀.X) 𝒰₇`. The result is `00 07 00 00`, encoding `𝒰₇ : 𝒰₀`. To run it directly:

~~~sh
mkdir -p etc/out
wat2wasm typechecker.wat -o etc/out/typechecker.wasm
node --input-type=module <<'JS'
import { readFile } from "node:fs/promises";
const { instance } = await WebAssembly.instantiate(await readFile("etc/out/typechecker.wasm"));
const { memory, prepare, run, size } = instance.exports;
const input = Buffer.from("0203000001000007", "hex");
const start = prepare(input.length);
new Uint8Array(memory.buffer, start, input.length).set(input);
const result = run();
if (!result) throw new Error("Rejected term");
console.log(Buffer.from(memory.buffer, result, size()).toString("hex")); // 00070000
JS
~~~

For a claimed type, supply a subject followed by its proposed classifier and call the exported `check()`. It returns 1 for a valid judgement and 0 otherwise. `run()` returns address 0 on rejection, and `size()` then returns 0. Read `memory.buffer` after each call that may grow memory. Copy any output you want to keep before reusing the arena. Readers require the shortest width and accept values through 2⁶³−1. Checking can use larger inferred ranks internally. If a normal form contains one, serializing it raises an error (a trap in Wasm). Actual capacity depends on the heap and call stack, and on the Wasm32 address space.

### Replaying earlier certificates

Earlier normsubst certificates used zero-terminated bijective base-255 ranks. The original consistency-paper attachment and the MM0 0.2 release use that encoding. The [historical checker](https://github.com/akuklev/pts-rk/blob/64f994f244d57f1be7ad0d3ea324430fe95e4683/normsubst-typechecker/archive/base255/typechecker.wat) remains available for replay. To convert a single term or a subject/classifier pair, run the following command. The converter validates the complete input before writing. [Migration tool](etc/migrate-base255.py) · [Verifier for the published bytes](archive/base255/typechecker.wat)

```sh
python3 etc/migrate-base255.py < legacy.bin > current.bin
# For the later two/eight-byte rank format:
python3 etc/migrate-base255.py --from-v6 < previous.bin > current.bin
```

## Extract and rebuild the paper

~~~sh
python3 etc/literate.py --extract etc/out
python3 etc/literate.py --jvm etc/out/jvm
bash etc/build-paper.sh
python3 etc/literate.py --listing
texlua etc/extract-pdf.lua typechecker.pdf etc/recovered
~~~

The first command extracts the value-type Kotlin and all WAT ranges from the manuscript. The second emits compilable JVM Kotlin and its immutable-collections runtime. After editing the kernel, copy the new `etc/out/typechecker.kt` to `etc/typechecker.kt`. The build compares a fresh extraction with the published sources.

The PDF build uses Pandoc, LuaLaTeX, latexmk and Biber. It publishes the paper and the numbered source listing beside the manuscript. Eleven links lead to the corresponding WAT listings on the scrolling appendix page. The build checks both directions of every link, all source ranges, the bibliography and the eight embedded files, including both differential test drivers and the Rocq examples.
