# An MM0 proof compiler for PTS-rk

This compiler takes an MM0 specification, its binary proof and the name of a public theorem. It supports hypothesis projection, scoped theorem calls and conversion through public and local definitions. It emits an annotated PTS-rk term and the type of the theorem in the selected interpretation. A recipient can check the pair independently with the existing normalizing-substitution checker. [Compiler design](DESIGN.md) · [Roadmap and acceptance tests](ROADMAP.md) · [Target checker and wire format](https://github.com/TurtlePU/pts-rk/pull/7)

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

Rebuild all nine with `python3 mm0-compiler/paper/build-modules.py` from the repository root. The build uses Literate Kotlin, Pygments, Pandoc, LuaLaTeX and latexmk. It checks every WAT source range and both directions of every comparison link before publishing the PDFs beside their sources. The extractor spells the package `ptsrk.mmzero.compiler` in stock Kotlin.

## Rebuild the Rocq proofs

Use the [standalone Rocq project](rocq/README.md) to check the exporter, reader and round-trip theorems. The release includes the checker WAT and the two typesetting helpers shared with the normalizing-substitution checker.

## Compile a named projection

From the repository root, these commands compile the public theorem `second` and compare the output with its distributed certificate.

```sh
build=$(mktemp -d)
bash mm0-compiler/build.sh "$build"
node mm0-compiler/compile.mjs "$build" mm0-compiler/fixtures/projections.mm0 \
  mm0-compiler/fixtures/projections.mmb second "$build/second.bin"
cmp "$build/second.bin" mm0-compiler/fixtures/second.bin
```

The default backend is Wasm. Append `jvm` to the compile command for the Literate Kotlin implementation. Both read the public specification and the proof, and emit the subject followed by its classifier. The host checks the pair with `normsubst-typechecker` and checks the original source bytes with `mm0-c` before publishing a file. Exit status 1 reports a proof, interface or format rejection. Status 2 reports a resource refusal. Both preserve an existing destination.

The default `projection` profile supports one strict provable sort and public theorems with 1–255 independent formula parameters and 1–255 ordered hypotheses. Each hypothesis and conclusion names a single parameter. A proof introduces the hypotheses and returns one of them. Hypotheses can repeat and appear in any order. [Public statement reader](signature.lkt) · [Proof and unification reader](mmb.lkt) · [Certificate emitter](compiler.lkt)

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

In the `binding` profile, an open metavariable becomes a function of its declared dependencies. The example uses an outer variable `x` and a fresh inner variable `d`. The unfolded body is `all d (conj (P x) (conj Q (atom d)))` in the target notation. The compiler emits the transparent definition as annotated lambdas. The stock checker accepts the projected hypothesis at the folded classifier by β-conversion. Both backends produce the same 462-byte pair. [MM0 statement](tests/fixtures/binding.mm0) · [Literal target tests](tests/binding.mjs) · [Kernel scope and reduction lemmas](rocq/theories/mm0_compiler/DependencyScope.v)

This profile covers converted hypothesis projections with public transparent definitions. The public file supplies each definition's equation. The selector finds the theorem by name, and `mm0-c` authenticates the public declaration, dependency masks and definition bodies against the binary. The compiler replays `Term`, `TermSave`, `Ref`, `Dummy`, `Hyp`, `Save`, `Conv`, `Refl`, `Sym`, `Cong` and `Unfold`. Its declaration reader accepts `UTerm`, `URef`, `UDummy` and the hypothesis delimiters. [Binding proof reader](binding-mmb.lkt) · [Scope-aware elaboration](binding.lkt)

## Call a theorem with a proof-level dummy

```sh
fixture=mm0-compiler/tests/fixtures/dummy
"${MM0RS:-mm0-rs}" compile --strip -W "$fixture.mm1" "$build/dummy.mmb"
node mm0-compiler/compile.mjs "$build" "$fixture.mm0" "$build/dummy.mmb" \
  with_dummy "$build/with-dummy.bin" wasm binding-calls
```

The `binding-calls` classifier adds one inhabitant per dummy-capable sort after the public axiom parameters. The choice of sorts comes from the declaration flags. Source dummy identities remain distinct for MM0's syntactic dependency checks. In the target, an unbound use of a dummy receives its sort's inhabitant, and a use bound by an operation receives that binder's variable. The 232-byte example proves the translated conclusion by applying `discharge d (point d)` with the supplied inhabitant. [MM0 proof](tests/fixtures/dummy.mm1) · [Original PTS typing](rocq/theories/mm0_compiler/inhabitation/Dummy.v)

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

## Verify and rebuild the 0.2.0 bundle

The bundle includes both compilers and their sources, the pinned tutorial proof, a manifest and an independent checker for the public theorem `id`. Its certificate proves `Π(A : W). Pr (imp A A)` under the nine listed theory parameters. The verifier reconstructs the classifier from the pinned public statement and checks the annotated subject at that type. [Bundle guide and theory parameters](release/BUNDLE.md)

```sh
node mm0-compiler/release/build.mjs "$MM0_SOURCE" "$PWD/_build/mm0-compiler-release"
release=$(mktemp -d)
tar -xzf _build/mm0-compiler-release/ptsrk-mm0-compiler-0.2.0.tar.gz -C "$release"
bundle="$release/ptsrk-mm0-compiler-0.2.0"
node "$bundle/mm0-compiler/release/verify.mjs" "$bundle"
node "$bundle/mm0-compiler/release/build.mjs" "$MM0_SOURCE" "$release/rebuilt"
```

Set `MM0_SOURCE` to the pinned upstream checkout and configure the build tools below. Add `--source` to the verification command to recheck the MM0 proof with `mm0-c`. The archive rebuilt byte for byte from two fresh build directories and from its extracted source. The tested toolchain used Kotlin/JVM 2.4.0, JDK 25.0.4, WABT 1.0.39, Node.js 20.2.0, Python 3.13.0 with Pygments 2.21.0 and mm0-rs 0.1.0. [Recorded extractor revision](https://github.com/akuklev/Literate_Kotlin/tree/1ab64148532da64ead6a1073c0f5444ddd1ddc08)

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

Set `MM0_SOURCE` to the pinned upstream checkout to test the tutorial theorem `id` against its original MM0 specification. Both the dependency-complete prefix and the full upstream MM1 file produce the same 970-byte certificate on both backends. Its independently reconstructed classifier occupies 359 bytes. [Tutorial proof test](tests/tutorial.mjs)
