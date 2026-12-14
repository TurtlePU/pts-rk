# A stock-checkable public theorem for MM0 chains

The `chain-cuts` profile exports a closed ground theorem with one predecessor at each link. Several independently named axioms may supply the seed or the same implication. The recipient needs the public MM0 specification, the theorem name and one XPR7 file. The recipient compares the public fields and every required classifier, then runs the stock Explicit PTS-rk checker. On a 64-atom chain the whole file is 2,539 bytes and its largest statement is 8 bytes. [Emitter and public comparison](chain-cuts.mjs) · [Stock checker](../../explicit/checker.lkt)

## What the public theorem says

Suppose the declarations include a seed `s : A` and two rules `f, g : A → B`. An interpretation supplies an arbitrary type for each atom and a separate realizer for each declaration. MM0 proofs `f s` and `g s` must therefore be able to denote different terms of type `B`.

Walk backwards from the named goal, grouping the incoming axioms at each atom in declaration order. The seed group chooses a value of its atom type. Each later group chooses a function from its predecessor atom type to the current atom type. Call each group a *cut*. At a cut, `X` stands for the type of the realizer being selected. Use rank 0 for the seed and rank 1 for the implication between two rank-zero atom types.

| Alternatives at a cut | Required public statements |
|---|---|
| Zero | One selector of type `Π(X : 𝒰ᵣ). X` |
| One | One selector of type `Π(X : 𝒰ᵣ). X → X` |
| Each further alternative | One more selector of type `Π(X : 𝒰ᵣ). X → X → X` |

For the example, let `q₀` be the seed selector, `q₁` the first edge selector and `q₂` the additional selector. Their interpretation in the original PTS-rk calculus is

```text
z  = q₀ A s
h  = q₂ (A → B) (q₁ (A → B) f) g
h z : B
```

The compiler replays the MMB proof. For `g s` it emits the second projection for `q₂`, so `h z` β-reduces to `g s`, even when `f` and `g` have identical types. A private unary lemma contributes the axiom calls retained in its result. A lemma that discards its premise also discards its premise’s calls. [Trace fidelity](../rocq/theories/mm0_compiler/explicit/ChainCuts.v) · [Distinct-realizer tests](../tests/chain-cuts.mjs)

## What the recipient checks

The file begins with the public theorem ordinal, followed in path order by each cut’s atom ordinal, number of alternatives and ordered axiom ordinals. Each number `i` is a checked entry `𝒰ᵢ : 𝒰₀`. The reader compares these declaration entries in full. At the end of the file it compares the literal classifier of **every** required selector. Private entries may appear between the two groups. Any stock-typable proof of the required classifier is admissible, including a reference to a private entry. The final selector alone expresses only the last choice. [Public reader](chain-cuts.mjs) · [Recipient command](../check-certificate.mjs)

When an essential link is removed, the backward walk reaches an atom with no incoming declaration. Its seed selector must inhabit `Π(X : 𝒰₀). X`. Rocq proves that **every** stock-checked file matching those public statements would give a closed inhabitant of this type, which original PTS-rk canonicity excludes. In the executable test, each of six declarations was removed in turn. Each fabricated file matched the damaged theory’s public fields and classifiers. Both stock checkers rejected its proof. Substituting an inhabited classifier made the stock check pass and the public comparison fail. [Missing-link theorem](../rocq/theories/mm0_compiler/explicit/ChainCutGap.v)

For any accepted file, Rocq eliminates its checked globals and instantiates the resulting selector terms at the types and axioms supplied by the model. The resulting application has the named goal in the original `Typing.typ` judgment. For every length of the canonical chain, `stock_original_model` closes this very construction at the exact original carrier, proof-family, atom and axiom telescope. The optional exporter constructs an ordinary XPR7 entry at that literal telescope. The recipient can verify the compact file directly. [General transport and erasure](../rocq/theories/mm0_compiler/explicit/ChainCuts.v) · [Exact telescope theorem](../rocq/theories/mm0_compiler/explicit/ChainCutTelescope.v) · [Optional literal export](instantiate-cuts.mjs)

## Size and checks

Let $C$ count cuts and $A$ count their declared alternatives. The compiler emits $1+2C+A$ public numbers and $A$ selectors on a proved chain. Each number takes at most 20 bytes, including its proof and classifier. Unary and binary selector entries take 24 and 38 bytes. With the header and entry count, the complete file is at most $72+40C+58A$ bytes. Each retained cut has an alternative and its axiom slots are distinct across the path. For $d$ public declarations before the named theorem this gives at most $72+98d$ bytes, or $25+96d$ compact-file words. The largest statement is at most **11 bytes or 7 term tokens**, independently of chain length and the number of duplicate axioms. The bounds include the complete public prefix and all proof annotations. [Whole-file bounds](../rocq/theories/mm0_compiler/explicit/ChainCuts.v)

| Atoms | Input MMB bytes | Complete XPR7 bytes | Largest statement in bytes |
|---:|---:|---:|---:|
| 1 | 108 | 81 | 8 |
| 8 | 430 | 354 | 8 |
| 32 | 1,534 | 1,291 | 8 |
| 64 | 3,007 | 2,539 | 8 |
| 129 | 5,997 | 5,077 | 8 |
| 255 | 11,793 | 10,243 | 8 |

Both stock checkers accepted every chain length from 1 to 255 atoms, the current public reader’s range. The extracted Rocq writer reproduced all 255 complete files and three files exercising distinct choices among equal declarations. A separate cut with 257 parallel axioms preserved the first, middle and last choices with an 11-byte maximum statement. At 64 atoms the optional literal export, including the compact file and its application under the model binders, is 91,132 bytes with a 970-byte final classifier. The general ground profile also handles multi-premise joins. Refinement of the executable byte readers to the Rocq judgments is scheduled for milestone 7. [Ground joins](ground-calls.md) · [Acceptance suite](../tests/chain-cuts.mjs) · [Extraction and kernel audit](../tests/check-explicit-rocq.sh) · [Roadmap](../ROADMAP.md)

## Reproduce

From the repository root, use a compiler build from `bash mm0-compiler/build.sh "$build"` and the public-specification build of `mm0-c`. The public reader defaults to the Wasm backend.

```sh
d="$build/cuts64"
node mm0-compiler/fixtures/ground-chain.mjs "$d" 64
"${MM0RS:-mm0-rs}" compile --strip -W "$d/chain.mm1" "$d/chain.mmb"
node mm0-compiler/compile.mjs "$build" "$d/chain.mm0" "$d/chain.mmb" last \
  "$d/last.xpr" wasm chain-cuts explicit
node mm0-compiler/check-certificate.mjs "$build" "$d/last.xpr" \
  --public "$d/chain.mm0" last chain-cuts
```

For the exhaustive test, build the JVM checker with `bash explicit/tools/build-kernels.sh` and run

```sh
export EXPLICIT_CHECKER_JAR="$PWD/explicit/_build/kernels/kernels.jar"
node mm0-compiler/tests/chain-cuts.mjs "$build" "$build/cut-fixtures" --all-chains
node mm0-compiler/tests/explicit.mjs "$build" --series --all-chains
```

Use the directory printed by the second command as `$fixtures`. Run `bash mm0-compiler/tests/check-explicit-rocq.sh "$fixtures" "$build/cut-fixtures"` for a fresh pristine-assumption, kernel and byte audit.
