# Open MM0 expressions in Explicit PTS-rk certificates

The `scoped` profile compiles definition-free MM0 proofs with binding operations, private lemmas, saved open expressions and proof-local dummy atoms. The input is a public MM0 specification and its stripped or indexed MMB v1 proof. The recipient needs the public specification, theorem name and XPR7 certificate. The public reader reconstructs the required links and checks the MM0 scope conditions. The stock Explicit PTS-rk checker checks the links' proof terms. [Compiler and recipient](symbolic.mjs) · [Scope checks](scope.mjs)

## The same expression under two binders

Suppose `C` may depend on atoms `u` and `v`. Form the expression `E = all w (mix C (atom w))`. The private lemma `relay {x z} (T:wff x)` proves `all x T` from a proof of `T`. Its mask permits `T` to depend on `x` and excludes `z`. Given one saved proof of `E`, call `relay u z E` and `relay v z E`. Both calls cite the very same expression and premise. When the first closure receives the value 17 for its bound atom, it evaluates `C(17,v)`. The second evaluates `C(u,17)`. Inside each closure the constructor `all w` binds its own atom. The test observes the two results in an algebra that distinguishes them and in the erased, separately stock-checked PTS term. [Acceptance examples](../tests/scoped.mjs)

Widen the declaration of `C` to allow a dependence on `z`. The original calls then violate the freshness condition. The tests change the mask in both the public source and its MMB proof. They also change just the corresponding field in an otherwise well-typed XPR7 file. The pinned source verifier rejects the first proof. The public recipient rejects the second using just the widened specification and certificate. A proof of the same widened statement succeeds when both calls use a fresh local dummy for the excluded atom. [Matched positive and negative controls](../tests/scoped.mjs)

## What is stored and proved

Each formal and operation result occupies one canonical XPR7 integer. Its low seven bits give the sort, its next bit marks an atom formal, and its remaining bits hold the dependency mask. Bit positions count earlier atom formals in order, skipping regular formals. Each retained proof dummy has a nullary expression record that declares a fresh identity of its sort. Later references cite that record. A dummy may occur in intermediate proofs and must stay out of statements, including private hypotheses and conclusions. [Wire-width and freshness proofs](../rocq/theories/mm0_compiler/explicit/ScopeMasks.v)

At a theorem call, every designated atom actual must be a lexical atom distinct from all atoms in preceding operands. For a regular actual the reader checks that every designated atom occurring in it is allowed by its formal mask. The two checks together cover later atom formals as well. A constructor takes lexical atoms at its binding positions. Its regular operands close over the positions selected by their masks, in declaration order. A bound operand is also passed as a value when the result mask retains it. Two binder positions of a constructor can name the same atom. The innermost binder supplies its value. [MM0 expression formation and theorem application](https://github.com/digama0/mm0/blob/0d414c0bfdaaeb7fea571895127abc1fa5a3d956/mm0.md#proof-files) · [Executable interpretation](scoped-model.mjs)

Rocq proves that a successful mask check preserves freshness and that substituting checked actuals commutes with reading a statement under nested annotated PTS binders. Simultaneous substitution commutes with weakening across any number of binders. Closing an operand and applying its selected arguments β-reduces to reading it in the updated atom environment, preserving its original PTS type. The substitution law holds for both public PTS parameters and the open actuals passed to subsequent private calls. [Scope and substitution theorems](../rocq/theories/mm0_compiler/explicit/Scoped.v)

The public interpretation includes one inhabitant per sort in which MM0 permits a proof dummy, after the public axiom parameters. The declared sort flags determine this part of the interface. Freshness concerns source atom identities, so distinct dummies may use the same supplied inhabitant. For the `with_dummy` fixture, Rocq proves that the original PTS classifier without the inhabitant has no closed proof and that the explicitly extended classifier has one. The executable test checks the exact extended classifier and observes the supplied value at both uses. [Inhabitance and obstruction](../rocq/theories/mm0_compiler/inhabitation/Dummy.v)

## Size and reproduction

An open expression is emitted once per declaration. Each theorem call pays for its ordered actual indices and premise and result links. Each retained dummy costs at most 28 bytes. The entire compact file costs at most **132 + 193D + 226P bytes**, with **at most 35 bytes per literal classifier**, on the XPR7 encoding. Here `P` counts physical proof instructions and `D` counts physical declarations, descriptors, hypothesis separators and unifier instructions as in the symbolic profile. These bounds cover repeated closings because their records refer to existing nodes. Materializing a literal PTS telescope is an optional additional output that may expand shared syntax. Executable refinement and the complete checking-time bound remain release milestones 6 and 7. [Wire theorems](../rocq/theories/mm0_compiler/explicit/ScopedWire.v) · [Cost model](symbolic.md)

| Doublings of E | Stripped MMB bytes | Compact XPR7 bytes | Proof-dependent bytes | Largest classifier |
|---:|---:|---:|---:|---:|
| 0 | 649 | 1,576 | 495 | 7 |
| 1 | 657 | 1,599 | 495 | 7 |
| 2 | 665 | 1,622 | 495 | 7 |
| 4 | 681 | 1,668 | 495 | 7 |
| 8 | 713 | 1,760 | 495 | 7 |

From the repository root, with the pinned MM0 and Kotlin tools available, run the following commands.

```sh
build=$(mktemp -d)
bash mm0-compiler/build.sh "$build"
f=mm0-compiler/tests/fixtures/dummy
"${MM0RS:-mm0-rs}" compile --strip -W "$f.mm1" "$build/dummy.mmb"
node mm0-compiler/compile.mjs "$build" "$f.mm0" "$build/dummy.mmb" with_dummy \
  "$build/dummy.xpr" wasm scoped explicit
node mm0-compiler/check-certificate.mjs "$build" "$build/dummy.xpr" \
  --public "$f.mm0" with_dummy scoped
node mm0-compiler/tests/scoped.mjs "$build" "$build/scoped"
```

Set `EXPLICIT_CHECKER_JAR` to the jar built by `bash explicit/tools/build-kernels.sh` to repeat the target checks on the JVM as well. The fresh Rocq driver accepts the scoped fixture directory as its fifth argument and generates it when omitted. It compares all five nested certificates and the dummy certificate byte for byte with the extracted encoder, and compares 4,610 dependency cases with the extracted guard. [Verification driver](../tests/check-explicit-rocq.sh) · [Recorded run](../../docs/direct-r-handoff/verification/mm0-compiler/scoped-2026-12-13.json)
