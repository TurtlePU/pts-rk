# An MM0 proof compiler for PTS-rk

The compiler authenticates an MM0 proof, selects a named public theorem and emits an Explicit PTS-rk XPR7 certificate. The independent recipient reconstructs the claim from the public specification and the chosen interpretation, then checks the certificate on Wasm or the JVM. The native profiles emit an annotated term and its classifier. [Download the standalone 0.4.0 bundle](release/ptsrk-mm0-compiler-0.4.0.tar.gz) · [Check the included proof](release/BUNDLE.md) · [Definition conversion and public interpretations](explicit/conversion.md) · [Scope, sharing and freshness](explicit/scoped.md) · [Symbolic calls and linear bounds](explicit/symbolic.md) · [Ground calls and model interpretation](explicit/ground-calls.md) · [Stock-checkable chain theorem](explicit/chain-cuts.md) · [Direct compiler, commands and measured bounds](explicit/README.md) · [Compiler design](DESIGN.md) · [Native target](https://github.com/TurtlePU/pts-rk/pull/7) · [Named-theorem correctness, physical size and replay cost](explicit/release-proof.md) [Byte-level correctness, verifier backends and budgets](explicit/runtime-refinement.md)

[Proof paper (PDF)](paper/hilbert-roundtrip.pdf) · [LaTeX–Markdown source](paper/hilbert-roundtrip.LaTeX.md) · [Literate translator](compiler.lkt)

Rebuild the companion paper with `bash mm0-compiler/paper/build.sh`. The build uses the internal-consistency manuscript’s LuaLaTeX template, checks verbatim Rocq listings against the verified source revisions, and verifies the links and embedded example in the finished PDF.

<a id="literate-kotlin-modules-pdf"></a>

## Literate Kotlin sources (PDF)

The nine sources share the package `pts-rk.mmzero.compiler`. Start with [the compiler introduction](compiler.pdf) for the round-trip theorem and a first example. Select **Wasm 🔍** beside a Kotlin listing to see the corresponding WebAssembly code alongside it in the appendix. **Back to listing** returns to the declaration.

| Compiler profile | Public statement reader | Binary proof reader | Certificate emitter |
| --- | --- | --- | --- |
| Hypothesis projections | [signature.pdf](signature.pdf) | [mmb.pdf](mmb.pdf) | [compiler.pdf](compiler.pdf) |
| Nonbinding theorem calls | [nonbinding-signature.pdf](nonbinding-signature.pdf) | [nonbinding-mmb.pdf](nonbinding-mmb.pdf) | [nonbinding.pdf](nonbinding.pdf) |
| Binding and conversion | [binding-signature.pdf](binding-signature.pdf) | [binding-mmb.pdf](binding-mmb.pdf) | [binding.pdf](binding.pdf) |

The bundled Explicit PTS-rk [checker](../explicit/checker.pdf) and [elaborator](../explicit/elaborator.pdf) have companion papers at their pinned source revisions. Rebuild all eleven PDFs with `python3 mm0-compiler/paper/build-modules.py` from the repository root. The build uses Literate Kotlin, Pygments, Pandoc, LuaLaTeX and latexmk. It checks every WAT source range and both directions of every comparison link before publishing the PDFs beside their sources. The extractor spells the package `ptsrk.mmzero.compiler` in stock Kotlin.

## Check the explicit target

The [direct compiler guide](explicit/README.md) gives the build and export commands. The Wasm checker is included. To run both stock backends from the repository root, build the JVM checker and set its location before running the suite.

```sh
bash explicit/tools/build-kernels.sh
export EXPLICIT_CHECKER_JAR="$PWD/explicit/_build/kernels/kernels.jar"
bash mm0-compiler/tests/check.sh
```

The [standalone Rocq project](rocq/README.md) contains the proof sources and their dependencies. See the [milestone 6 proof and cost bounds](explicit/release-proof.md) and [release roadmap](ROADMAP.md#linear-explicit-pts-rk-release).

## Compile a native projection

From the repository root, these commands compile the public theorem `second` and compare the output with its distributed certificate.

```sh
build=$(mktemp -d)
bash mm0-compiler/build.sh "$build"
node mm0-compiler/compile.mjs "$build" mm0-compiler/fixtures/projections.mm0 \
  mm0-compiler/fixtures/projections.mmb second "$build/second.bin" wasm projection native
cmp "$build/second.bin" mm0-compiler/fixtures/second.bin
```

Replace `wasm` with `jvm` to run the native compiler on the JVM. Both read the public specification and the proof, and emit the subject followed by its classifier. The host checks the pair with `normsubst-typechecker` and checks the original source bytes with `mm0-c` before publishing a file. Exit status 1 reports a proof, interface or format rejection. Status 2 reports a resource refusal. Both preserve an existing destination.

The compiler and its bundled checker use the [shared Nat encoding](../explicit/FORMAT.md) for universe ranks and de Bruijn indices. Certificates from release 0.2 use base-255 ranks and can be converted with the [migration tool](../normsubst-typechecker/etc/migrate-base255.py).

The native `projection` profile supports one strict provable sort and public theorems with 1–255 independent formula parameters and 1–255 ordered hypotheses. Each hypothesis and conclusion names a single parameter. A proof introduces the hypotheses and returns one of them. Hypotheses can repeat and appear in any order. [Public statement reader](signature.lkt) · [Proof and unification reader](mmb.lkt) · [Certificate emitter](compiler.lkt)

For example, both distributed theorems take parameters `P Q` and hypotheses `p : P`, `q : Q`. Interpreting formula parameters as rank-zero types gives these closed certificates.

| Theorem | Annotated subject | Independently requested type |
| --- | --- | --- |
| `first` | `λ(P:𝒰₀)(Q:𝒰₀)(p:P)(q:Q). p` | `Π(P:𝒰₀)(Q:𝒰₀)(p:P)(q:Q). P` |
| `second` | `λ(P:𝒰₀)(Q:𝒰₀)(p:P)(q:Q). q` | `Π(P:𝒰₀)(Q:𝒰₀)(p:P)(q:Q). Q` |

## Compile a proof with two rule applications

The `nonbinding` profile represents each source sort by a carrier and each provable sort by a proof family. Nonbinding term symbols become operations on the carriers. Each public axiom becomes an explicit parameter with the type derived from its declaration. Calls to earlier public or local theorems use their compiled proofs.

```sh
fixture=mm0-compiler/tests/fixtures/composition
"${MM0RS:-mm0-rs}" compile --strip -W "$fixture.mm1" "$build/composition.mmb"
node mm0-compiler/compile.mjs "$build" "$fixture.mm0" "$build/composition.mmb" \
  two "$build/two.bin" wasm nonbinding
```

The example has two provable sorts. It interprets the first as codes for types in `𝒰₀` and the second as codes for types in `𝒰₁`. The tests supply carriers `𝒰₀` and `𝒰₁`, identity proof families, an operation that forms an ordinary arrow, and a realizer for modus ponens that applies its function argument. The resulting certificate checks at `Π(P Q R:𝒰₀). P → (P → Q) → (Q → R) → R`. The test runner writes the specialized pairs as `*-arrows.bin` under its reported fixture directory. [Public specification](tests/fixtures/composition.mm0) · [MM1 proofs](tests/fixtures/composition.mm1) · [Literal classifiers and realizers](tests/composition.mjs)

The profile accepts up to 16 strict sorts, 255 term declarations and 4096 judgments. Sort declarations come first, followed by term declarations and then axioms and theorems. Parameters and hypotheses have arities from 0 to 255. Expressions use typed prefix notation with depth at most 64. The binary proof commands are `Term`, `TermSave`, `Ref`, `Hyp`, `Thm`, `ThmSave` and `Save`. The normalized proof graph has a limit of 131,072 nodes per replayed theorem. [Public statement reader](nonbinding-signature.lkt) · [Proof and unification reader](nonbinding-mmb.lkt) · [Proof elaboration](nonbinding.lkt)

## Compile a definition unfolding beneath a binder

```sh
fixture=mm0-compiler/tests/fixtures/binding
"${MM0RS:-mm0-rs}" compile --strip -W "$fixture.mm1" "$build/binding.mmb"
node mm0-compiler/compile.mjs "$build" "$fixture.mm0" "$build/binding.mmb" \
  folded "$build/folded.bin" wasm binding
```

In the `binding` profile, an open metavariable becomes a function of its declared dependencies. The example uses an outer variable `x` and a fresh inner variable `d`. The unfolded body is `all d (conj (P x) (conj Q (atom d)))` in the target notation. The compiler emits the transparent definition as annotated lambdas. The stock checker accepts the projected hypothesis at the folded classifier by β-conversion. Both backends produce the same 238-byte pair. [MM0 statement](tests/fixtures/binding.mm0) · [Literal target tests](tests/binding.mjs) · [Kernel scope and reduction lemmas](rocq/theories/mm0_compiler/DependencyScope.v)

This profile covers converted hypothesis projections with public transparent definitions. The public file supplies each definition's equation. The selector finds the theorem by name, and `mm0-c` authenticates the public declaration, dependency masks and definition bodies against the binary. The compiler replays `Term`, `TermSave`, `Ref`, `Dummy`, `Hyp`, `Save`, `Conv`, `Refl`, `Sym`, `Cong` and `Unfold`. Its declaration reader accepts `UTerm`, `URef`, `UDummy` and the hypothesis delimiters. [Binding proof reader](binding-mmb.lkt) · [Scope-aware elaboration](binding.lkt)

## Call a theorem with a proof-level dummy

```sh
fixture=mm0-compiler/tests/fixtures/dummy
"${MM0RS:-mm0-rs}" compile --strip -W "$fixture.mm1" "$build/dummy.mmb"
node mm0-compiler/compile.mjs "$build" "$fixture.mm0" "$build/dummy.mmb" \
  with_dummy "$build/with-dummy.bin" wasm binding-calls
```

The `binding-calls` classifier adds one inhabitant per dummy-capable sort after the public axiom parameters. The choice of sorts comes from the declaration flags. Source dummy identities remain distinct for MM0's syntactic dependency checks. In the target, an unbound use of a dummy receives its sort's inhabitant, and a use bound by an operation receives that binder's variable. The 124-byte example proves the translated conclusion by applying `discharge d (point d)` with the supplied inhabitant. [MM0 proof](tests/fixtures/dummy.mm1) · [Original PTS typing](rocq/theories/mm0_compiler/inhabitation/Dummy.v)

The profile adds `Thm`, `ThmSave`, `ConvCut` and `ConvSave` to the binding replay and preserves `UTermSave` aliases. The theorem's dependency masks determine which atoms to abstract in each actual argument. The compiler emits each reachable earlier theorem once as an annotated let binding. Sorts, public operators, local definitions and judgments may be interleaved. Public equations and judgment headers use the public term vocabulary. [Binding-call tests](tests/binding-calls.mjs) · [Local-definition tests](tests/local-definitions.mjs)

## Compile a theorem with a concrete interpretation

`binding-concrete` accepts interfaces that omit the equations of public definitions. It uses their implementations from the verified MMB as part of the interpretation. The classifier contains those implementations and abstracts over the public axioms. The compiler replays only the theorem's dependency closure, and the original verifier checks the entire MMB.

```sh
example="$MM0_SOURCE/examples/peano"
"${MM0RS:-mm0-rs}" compile --strip -W "$example.mm1" "$build/peano.mmb"
node mm0-compiler/compile.mjs "$build" "$example.mm0" "$build/peano.mmb" \
  divmod "$build/divmod.bin" wasm binding-concrete
node mm0-compiler/check-certificate.mjs "$build" "$build/divmod.bin"
```

Add a file containing an independently chosen classifier as the final argument to `check-certificate.mjs` to require an exact type match. The general certificate command checks the PTS-rk judgment. The compiler also checks its MM0 provenance. [Peano prefix and classifier tests](tests/peano.mjs) · [Full corpus fixtures](tests/corpus.mjs)

The compiler accepts stripped and indexed MMB v1 from the pinned toolchain. Join a specification's imports with `mm0-rs join` before compiling. The source file plus theorem name, the original MMB, the normalized reader output and the certificate each have a 1 MiB limit. The binding caller supports 128 sorts, 4,096 term declarations, 4,096 judgments, 55 atoms per declaration, up to 255 ordinary parameters and a decoded expression depth of 64. [Wide and indexed input tests](tests/wide.mjs)

Each verification process has a 4,000 ms deadline by default. The PTS-rk checker also has a 64 MiB Wasm linear-memory cap. Binding-call checks can verify a chain of annotated lets one lemma at a time using the stock checker. Set `MM0_VERIFY_TIMEOUT_MS` and `PTSRK_CHECK_MEMORY_MIB` to positive integers to adjust the verification bounds. [Verification runner](verification.mjs) · [Resource tests](tests/verification-limits.mjs)

## Qualify the explicit compiler

The release regression rebuilds the tutorial, HOL and Peano in stripped and indexed MMB v1. For each of the 111 public theorem names it checks the interpretation against its recorded SHA-256, compiles on JVM and Wasm, and runs each public recipient in a separate process. The four outputs for each theorem must be byte-identical and reproduce the recorded certificate size and SHA-256. [Regression driver](tests/explicit-corpus.mjs) · [Per-theorem reference data](../docs/direct-r-handoff/verification/mm0-compiler/linear-release-8-preflight-2026-12-14.json)

Set `MM0_SOURCE` to the MM0 checkout at `0d414c0bfdaaeb7fea571895127abc1fa5a3d956`. Use `mm0-rs` and a specification-aware `mm0-c` built at that revision. Set `MM0RS` and `MM0C` to their paths if they are outside `PATH`. With `MM0_SOURCE` set and the Kotlin and WABT tools configured, the full suite builds a missing stock JVM kernel and runs the corpus regression.

```sh
bash mm0-compiler/tests/check.sh
```

To run just the corpus regression, use an existing stock JVM kernel or set `EXPLICIT_CHECKER_JAR` to its path. From a fresh checkout the first command builds it.

```sh
bash explicit/tools/build-kernels.sh
build=$(mktemp -d)
node mm0-compiler/tests/explicit-corpus.mjs "$build" "$MM0_SOURCE"
```

The driver prints its output directory and writes `qualification.json` after all checks pass. The report lists each public name and the opcodes used through the last public theorem in each input. Negative controls cover `Sorry`, unfinished conversions, changed sort flags, wrong theorem names, mismatched interpretation pins and one-byte-short budgets. A failed compilation must preserve the previous certificate.

To compare checking costs, run `python3 mm0-compiler/bench/checking_cost.py /tmp/mm0-costs --mm0 "$MM0_SOURCE"` from the repository root with the same toolchain. The comparison records direct MM0 authentication, compilation, independent public reconstruction and both stock kernels on the same proofs. It includes repeated short calls and wide definition bodies. [Measurements, accounting and reproduction](explicit/checking-cost.md)

## Use and reproduce the standalone release

Release 0.4.0 contains the general producer, independent public recipient, both stock kernels, the native exporters and the pinned MM0 verifier’s portable C source. The tutorial’s `id` compiles to 793 bytes of XPR7. From the extracted bundle, check the certificate with Node.js alone.

```sh
node mm0-compiler/check-certificate.mjs build tutorial/id.xpr \
  --public tutorial/id.mm0 id --interpretation tutorial/id.pin
```

With a specification-aware `mm0-c` on PATH, `node mm0-compiler/compile.mjs build PUBLIC.mm0 PROOF.mmb THEOREM OUTPUT.xpr` produces the general certificate. Supply `--interpretation PIN` whenever the public specification omits a required definition body. The guide also shows how to build the included C verifier offline, select the JVM and reproduce the native example. [Bundle guide](release/BUNDLE.md)

To reproduce the published 0.4.0 bundle byte for byte, select its release revision. The test builds two clean copies in different time zones, verifies the extracted archive and rebuilds it from its own sources.

```sh
bash mm0-compiler/tests/release-repro.sh "$MM0_SOURCE" /tmp/mm0-release \
  f7ec78ab059b29f18bfaba18fcb83f3222dd98d3
```

## Round-trip an original Hilbert typing certificate

A native input is the annotated subject followed by its classifier, in the normalizing-substitution checker’s wire format. With the pinned MM0 and Kotlin tools configured, the following commands build the specialized reader, check the native input and export its public theorem and stripped MMB into a new directory.

```sh
bash mm0-compiler/hilbert-reader/build.sh "$compiler_build" "$reader_build"
node mm0-compiler/hilbert-reader/roundtrip.mjs "$compiler_build" "$reader_build" \
  original.bin exported
node mm0-compiler/hilbert-reader/read.mjs "$compiler_build" "$reader_build" \
  exported/theorem.mm0 exported/theorem.mmb certified --backend jvm > recovered.bin
cmp original.bin recovered.bin
```

The exporter verifies the MMB against the public statement with `mm0-c`. It reads the same file through the extracted Rocq byte reader and through both compiler front ends before publishing. To read an existing ground `h M A` theorem over the fixed theory, use `read.mjs` with its public name. The default intake is Wasm. Pass an optional native pin immediately after the name to require that exact judgment. Both front ends share the trace expansion, extracted ground checker and native encoder. [File and wire theorems](HILBERT-ROUNDTRIP.md#milestone-5-result-9-december-2026)

The theorem covers every closed original typing whose generated operands fit the MMB instruction format and whose file fits in 1 MiB. The CLI has additional execution limits. In particular, the binding readers allow expression depth 64, and general Hilbert proof search can exceed its deadline. CLI status 1 reports a rejected input, unsupported profile or other error. Status 2 reports an identified resource limit. Set `MM0_VERIFY_TIMEOUT_MS` to change the verifier and export-search deadlines. [Independent tests](tests/hilbert-roundtrip/binary.mjs)

Reproduce the file and wire audit with `PTSRK_PRISTINE_THEORIES=/absolute/path/to/pristine/default/theories bash mm0-compiler/tests/hilbert-roundtrip/check-binary.sh "$compiler_build"`. The earlier open-substitution and extended-theory controls are in `check-reader.sh` in the same directory.

## Reproduce the checks

```sh
bash mm0-compiler/tests/check.sh
```

Install Python 3 with Pygments, Literate Kotlin, a JDK and Kotlin/JVM, WABT, Node.js and the MM0 C verifier with specification parsing enabled. The test suite also needs the pinned `mm0-rs` to generate new inputs. The runner accepts `LITERATE_KOTLIN_DIR` (default `~/air/Literate_Kotlin`), `JAVA_HOME`, `KOTLINC`, `WAT2WASM` and `MM0C`; use `MM0RS` to select the fixture generator. The reference MMB is included. Regeneration using `mm0-rs` is documented with the fixture. The checker is assembled directly from the sibling subproject. [Literate Kotlin extractor](https://github.com/akuklev/Literate_Kotlin/tree/1ab64148532da64ead6a1073c0f5444ddd1ddc08) · [MM0 toolchain](https://github.com/digama0/mm0/tree/0d414c0bfdaaeb7fea571895127abc1fa5a3d956)

The suite rebuilds both compiler backends and the independent checker. Projection checks cover reordered declarations, renamed parameters and repeated premises. The binding suites exercise direct, local, public and saved theorem calls, unfolding and a forbidden dependency in a theorem application. They also compare different proofs at the same classifier and verify the proof-level dummy specialization. The release test replays both compilers from the extracted archive and rejects a well-typed certificate of a different theorem even when its manifest hashes match. [Projection tests](tests/milestone.mjs) · [Composition tests](tests/composition.mjs) · [Binding tests](tests/binding.mjs) · [Binding-call tests](tests/binding-calls.mjs) · [Release tests](tests/release.mjs)

Set `MM0_SOURCE` to the pinned upstream checkout to test the tutorial theorem `id` against its original MM0 specification. Both the dependency-complete prefix and the full upstream MM1 file produce the same 490-byte certificate on both backends. Its independently reconstructed classifier occupies 182 bytes. [Tutorial proof test](tests/tutorial.mjs)
