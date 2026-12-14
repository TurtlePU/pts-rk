# A linear certificate for nonbinding MM0 proofs

The `symbolic` profile takes an MM0 specification, the name of a public theorem and a stripped or indexed MMB v1 proof. It emits one XPR7 file. A recipient needs the public specification and the name. The proof may use parameters of different sorts, operations of arbitrary arity, private lemmas, saved expressions and saved premise proofs. Binding, dummies and definitional conversion have separate release milestones. [Compiler and recipient](symbolic.mjs) · [Roadmap](../ROADMAP.md)

## What the recipient establishes

Consider a rule taking a proof of `p x` to a proof of `q x`. Let `d₀(x) = x` and `dₖ₊₁(x) = f(dₖ(x), dₖ(x))`. The theorem in the test calls the rule at both `dₖ(A)` and `dₖ(B)`. The two expressions have the same sort. Each needs its own identity so that a proof about the first expression cannot supply the premise about the second.

Each declaration has a table of expressions in dependency order. A leaf names a formal parameter or nullary operation. A constructor names its operation and earlier children. The reader checks the sorts and interns the nodes. An expression used in both the statement and the proof gets one entry. A theorem call records the earlier declaration, the ordered actual arguments, earlier premise proofs and its claimed result. A saved proof can supply several operands through references. A private lemma has its own table and one proof. [MMB replay](nonbinding.mjs) · [Public checker](symbolic.mjs)

Each expression gets a distinct earlier stock declaration `Kᵢ : 𝒰₁`. To connect an offered proof at expression `i` to a required proof at expression `j`, the file supplies a term of type `Kᵢ → Kⱼ`. For matching indices the compiler emits the identity function. The recipient reconstructs the classifier of each such term. It substitutes the call's actual indices into the callee's statement, looking up each constructor in the caller's table. It compares all premise classifiers, the result classifier and the link to the declared goal. Stock checking determines whether the supplied bodies inhabit those classifiers.

Why does this enforce equality? Earlier stock globals are opaque. In a model of their signature, one expression tag can denote the inhabited type `𝒰₀ → 𝒰₀` and a different tag the empty type `Π(X : 𝒰₀). X`. Every intervening checked entry extends that model by its own subject. A checked link between distinct tags would send the identity function to an inhabitant of the empty type. Rocq proves this argument for arbitrary checked bodies. It also proves that the emitted identity checks for matching tags. [Tag separation, matching and typed substitution](../rocq/theories/mm0_compiler/explicit/Symbolic.v)

The public reader compares the parameter sorts, ordered hypotheses and conclusion of each public assertion through the requested theorem. Only an authenticated public axiom supplies a law. Every theorem, including a private one, must have a body built from hypotheses and earlier declarations. Interpret a carrier and its operations in any model of the public theory. Substituting arguments into a shared statement and then interpreting it gives the same result as first interpreting its arguments. The proof graph therefore yields an inhabitant of the selected proposition in the original PTS-rk typing judgment, with the axiom realizers and premise order recorded in the certificate. For inspection, the optional specializer materializes that inhabitant under the literal model telescope. Requesting this expanded output can take additional space. [Formal interpretation](../rocq/theories/mm0_compiler/explicit/Symbolic.v) · [Literal telescope](symbolic-model.mjs)

## Size and work

Each new expression has a physical origin in its own declaration. A formal parameter comes from its descriptor. An application comes from a constructor in the unifier or the proof. A saved reference reuses that origin. To write a retained node the compiler consumes its origin exactly once. An instantiation performs lookups and emits references to existing nodes. It writes one link per premise and one for the result, regardless of the size of the actual expression.

Let `P` count physical instructions in theorem proof bodies and `D` count sort records, operation records and their arguments, assertion records, parameter descriptors, hypothesis delimiters and unifier instructions. Each unit occurs in the original deduplicated MMB. Unused data and the optional index can increase the input size. For the physical XPR7 integer encoding, Rocq gives the following upper bounds. [Wire definitions and proofs](../rocq/theories/mm0_compiler/explicit/SymbolicWire.v)

| Quantity | Bound |
|---|---:|
| Proof-dependent bytes | 226 P |
| Declaration-dependent bytes including the header | 132 + 193 D |
| Bytes in any literal classifier | 35 |

A constructor with many children still charges each child once. Each token in a prefix unifier fills one pending slot. In a complete forest the number of child slots plus the number of roots equals the number of tokens. In a proof, every consumed expression or premise was previously pushed, and each instruction pushes at most one item. These two balances give constants independent of arity, sharing depth and the CLI byte limit. They bound the emitted word counts as well as serialized bytes.

In the indexed record model, receiving a call visits the distinct nodes and child references of the callee's statement once, plus its actual and premise references. It never follows the callee's proof. This charges repeated reads to the same deduplicated statements reread by MM0. Public text parsing and import resolution are separate input costs. In particular the sum of child slots is bounded by the number of unifier tokens even when an actual denotes a large shared expression. The combined checker time and space theorem and the refinement of the executable readers belong to milestones 6 and 7. [Release cost model](../EXPLICIT-TARGET.md#what-to-prove-about-size-and-time)

## Measurements and reproduction

The two public actuals were instantiated with two different pairs of model values. The test specializes the depth-two proof to an ordinary PTS-rk telescope and checks the resulting applications. It also changes one actual to a different expression of the same sort. After its classifiers are corrected to match the forged call, the public comparison succeeds and both stock checkers reject the proof. A separate example uses a shared doubling expression entirely inside a private lemma and its caller. [Test generator and controls](../tests/symbolic.mjs)

| Doubling depth | Stripped MMB bytes | Theorem proof-body bytes | XPR7 bytes | Largest classifier |
|---:|---:|---:|---:|---:|
| 0 | 426 | 52 | 1,002 | 7 |
| 2 | 452 | 66 | 1,114 | 7 |
| 4 | 476 | 78 | 1,210 | 7 |
| 8 | 524 | 102 | 1,394 | 7 |
| 12 | 572 | 126 | 1,578 | 7 |
| 8, private | 404 | 74 | 1,036 | 7 |

The public reader resolves relative imports once, preserves sort flags and interprets delimiter, prefix, infix, mixfix and coercion declarations. The compiler authenticates the resolved text and original MMB with specification-aware `mm0-c`. Both compiler backend selections use this shared public reader and emitter. The stock JVM and Wasm kernels check the resulting XPR7 independently. An extracted Rocq writer generates the complete certificate for all six public doubling depths, including every classifier, proof and framing byte. [Public reader](symbolic-public.mjs) · [Extraction and kernel audit](../tests/check-explicit-rocq.sh)

From the repository root, with the pinned tools on the path, the following commands compile a theorem with shared premises and verify it using just the public inputs.

```sh
build=$(mktemp -d)
bash mm0-compiler/build.sh "$build"
f=mm0-compiler/tests/fixtures/composition
"${MM0RS:-mm0-rs}" compile --strip -W "$f.mm1" "$build/proof.mmb"
node mm0-compiler/compile.mjs "$build" "$f.mm0" "$build/proof.mmb" shared \
  "$build/shared.xpr" wasm symbolic explicit
node mm0-compiler/check-certificate.mjs "$build" "$build/shared.xpr" \
  --public "$f.mm0" shared symbolic
node mm0-compiler/tests/symbolic.mjs "$build"
```

Set `EXPLICIT_CHECKER_JAR` to the jar produced by `bash explicit/tools/build-kernels.sh` to include the stock JVM kernel in this test. For a fresh Rocq check, run the full fixture series with `node mm0-compiler/tests/explicit.mjs "$build" --series --all-chains` and pass the printed directory to `bash mm0-compiler/tests/check-explicit-rocq.sh`. The driver generates any missing ground, chain-cut and symbolic fixtures. The 13 December run checked 243 libraries and 79 closed declarations, and reproduced the pristine kernel assumption report. [Verification record](../../docs/direct-r-handoff/verification/mm0-compiler/symbolic-2026-12-13.json)
