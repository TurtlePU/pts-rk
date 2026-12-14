# Ground MM0 calls in Explicit PTS-rk

The `ground-calls` profile accepts one strict provable sort, nullary atom symbols and rules with any number of ordered premises. The selected theorem may have hypotheses. Earlier theorems and private lemmas may be used, a rule may repeat a premise, and distinct axioms may have the same statement. The producer authenticates the original MMB with specification-aware `mm0-c`. The output is one ordinary XPR7 file. [Compiler](ground-calls.mjs) · [Public checker](../check-certificate.mjs)

## A diamond with a saved proof

Take two facts of type A, two rules A → B, branches B → C and B → D, and a join C → D → E. In the test, a private lemma takes two proofs of A, applies the *second* A → B rule to the *second* argument and saves the result. Both branches use that saved proof. The resulting PTS term in an arbitrary model denotes `join (left (also y)) (right (also y))`. The certificate contains the call to `also` once. Swapping the two equally typed facts changes this observable result. A separate pair-valued test distinguishes both orders of equal-typed arguments. [Authenticated examples and literal telescope comparison](../tests/ground-calls.mjs)

## Bounded statements and operands

Give each atom and distinct remaining function type a global carrier K. The type of a value is K → K, written V(K). To represent a rule A → B → C, intern B → C first and then A → (B → C). The entry for a new function carrier is formed from two earlier value types. Two further entries give its introduction and elimination operations. Every subsequent use cites the same global ordinals. Separate axiom ordinals preserve different realizers of identical declarations. [Emitter and public declarations](ground-calls.mjs)

The source replayer retains object identity for MMB heap references. In a private lemma a multiply used proof becomes a local let, even if it mentions a hypothesis. The selected theorem has a global for each supplied hypothesis, so its call graph can be emitted in dependency order. A saturated call becomes one global proof, with an intermediate entry after each 64 operands in a wider call. This keeps deeply nested wide calls within the stock checker's recursive descent budget. Changing the cut interval affects framing and execution depth. The public theorem and operand order are independent of it. [Source replay](nonbinding.mjs) · [Wire definitions](../rocq/theories/mm0_compiler/explicit/GroundCallWire.v)

A value type takes at most 35 bytes with the executable's 16-byte maximum Nat width. Opening the function and supplying its two literal annotations adds at most 88 bytes to an operand's own proof. A plain reference costs at most 17, closing a global adds at most 36, and a local let adds at most 142 besides its body and actual. The largest classifier, for introduction or elimination, contains three value types and two product tags, at most **107 bytes**. These bounds include wide ordinals and are independent of the arity, reuse count and CLI file cap. [Field and statement bounds](../rocq/theories/mm0_compiler/explicit/GroundCallWire.v)

A declaration introduces at most one new suffix per premise. Each retained call contributes its head and a bounded number of fields per operand. Each source stack item consumed was supplied by an earlier instruction. Reusing an item requires a fresh push, and an instruction pushes at most once. Each retained shared node contributes one binding and each edge a reference or an inline operand. Every additional closed entry can be charged to a call or its next operand. This gives O(D) declaration output and O(P) proof output, including annotations and framing. In Rocq, `operand_budget` proves the stack inequality and `complete_file` bounds all serialized templates by their declaration and proof counts. Refining those counts to every byte of the production readers and writer belongs to the release-wide proof. [Counting theorems](../rocq/theories/mm0_compiler/explicit/GroundCallWire.v) · [Source cost convention](../EXPLICIT-TARGET.md#what-to-prove-about-size-and-time)

## What the public check establishes

The public reader computes which atoms follow from the selected hypotheses and earlier axioms. A queue records the first firing for each atom. Each premise occurrence has one waiting-list entry, including repeats. A separate pass checks each reason against earlier firings and verifies that the final set is closed under the public rules. Together these passes take linear work in the ground declarations. A cycle without a seed cannot introduce its own first firing. For a reached goal the final classifier is its nominal value type. For an unreached goal the reader requires Π(X : 𝒰₀). X. The reader pins the ordered public prefix and this classifier. The stock checker checks all proof rows, including arbitrary private helpers. [Public check](ground-calls.mjs) · [Original PTS soundness and canonicity argument](../rocq/theories/mm0_compiler/explicit/GroundCalls.v)

The positive ground closure already supplies a derivation of the public goal. Stock checking alone at a reached atom's endofunction type cannot establish which proof MM0 used. The file's private body carries that additional information. To recover it in a model, interpret an atom carrier by its actual proposition A. Represent a witness x by λ(_ : A). x. A first-firing derivation supplies a default d : A, so applying this representation to d recovers x. At a function carrier F = V(K) → V(L), introduction sends f to λ(_ : F). f. Elimination applies that box to the well-typed default λ(_ : V(K)). λ(y : L). y and then to the supplied operand. Elimination after introduction therefore β-reduces to the original application. [Model operations, typing and ordered β-reduction](../rocq/theories/mm0_compiler/explicit/GroundCalls.v)

Interpret each usable public rule by wrapping its actual model realizer, opening each argument at the default for its own atom. A rule with an unreachable premise can take the identity at its nominal value type. A fully supplied source call requires all its premises to be reachable. For the selected hypotheses use their supplied model witnesses. A private entry can use its own checked body under these assignments. The theorem `decoded_checked_subject` opens the erased subject of the actual final entry at a default obtained from the public plan, and derives its original PTS-rk typing under the interpreted signature. The optional specializer reads the actual XPR7 instructions and produces a separately stock-checked proof at the literal carrier, proof-family, atom, axiom and hypothesis telescope. Its output can expand a shared proof into a tree. The published certificate and its verification require only the compact file and public specification. [Specializer](ground-model.mjs) · [Typed interpretation of private entries](../rocq/theories/mm0_compiler/explicit/GroundCalls.v)

## Measurements and reproduction

| Source | Stripped MMB bytes | XPR7 entries | XPR7 bytes | Largest statement |
|---|---:|---:|---:|---:|
| Closed diamond | 421 | 76 | 1,394 | 17 |
| Diamond with two open hypotheses | 428 | 80 | 1,430 | 17 |
| Arity 128, one call | 899 | 528 | 22,045 | 23 |
| Arity 128, sixteen nested calls | 4,754 | 558 | 62,695 | 23 |
| Private lemma with 256 hypotheses | 1,690 | 787 | 41,900 | 21 |
| Saved binary doubling, depth 32 | 292 | 54 | 1,567 | 17 |

The suite crosses eight arities from 1 to 128 with three call counts and varies saved-proof depth separately. At depth 32 the expanded tree has 2³² occurrences of the fact. The suite also checks a hypothesis-only projection, a cyclic negative case, changed public declarations, distinct axiom and operand choices, an independently typed extra private helper, stripped and indexed input, and both JVM and Wasm public readers and stock checkers. The Rocq oracle compares every byte of the 24 arity-by-call-count files, the complete open private-lemma proof in each diamond, and the public first-firing plans, including forged reasons. [Tests and measurement generator](../tests/ground-calls.mjs) · [Extraction and kernel audit](../tests/check-explicit-rocq.sh)

The standard pinned `mm0-c` build authenticates a private lemma with 256 hypotheses and reports a hypothesis-stack capacity refusal at 257. Rebuilding the same verifier with its documented `HYP_STACK_SIZE` set to 512 authenticated the 257-hypothesis fixture. Both stock target checkers accepted its 42,077-byte certificate and its 180-byte literal model specialization, which selects the last hypothesis. The mathematical translation covers every finite arity. The prototype also observes its file, timeout and memory budgets. [MM0 verifier capacities](https://github.com/digama0/mm0/blob/0d414c0bfdaaeb7fea571895127abc1fa5a3d956/mm0-c/README.md) · [Executable limits](../verification.mjs)

With the compiler and stock checkers built, run the following from the repository root. Set `EXPLICIT_CHECKER_JAR` to the built stock JVM checker to include it in the standalone regression.

```sh
node mm0-compiler/compile.mjs "$build" input.mm0 input.mmb result result.xpr wasm ground-calls explicit
node mm0-compiler/check-certificate.mjs "$build" result.xpr --public input.mm0 result ground-calls
node mm0-compiler/explicit/ground-model.mjs "$build" input.mm0 result result.xpr original.xpr
node mm0-compiler/tests/ground-calls.mjs "$build" "$work/ground"
```

To require the wider source-verifier test, select that build with `MM0C` and append `--extended-arity` to the regression command.

The finite public closure is specific to nullary ground atoms. A parameterized declaration can have infinitely many ground instances. The next release milestone must preserve symbolic instances and their sharing on both sides of the public interface. [Reassessed roadmap](../ROADMAP.md#linear-explicit-pts-rk-release)
