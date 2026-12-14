# Relative XPR7 proofs for ground unary MM0

The `tagged-unary` profile meets the linear certificate and statement bounds for finite theories of nullary propositions, facts and one-premise rules. The 64-atom chain compiles to **2,074 bytes**. Its longest statement is **11 bytes**, including every public axiom and intermediate lemma. A recipient verifies the named relative proof from the public MM0 declaration and XPR7 file. An optional interpreter produces the original universally quantified PTS-rk theorem from those same two inputs. [Compiler and recipient](tagged.mjs) · [Arbitrary-model interpreter](instantiate-tagged.mjs)

## What the public check establishes

Give atom $i$ the label type $M_i=Π(\_:𝒰_i).\,𝒰_0$. The universe rank distinguishes atoms by literal equality. For each public axiom preceding the selected theorem, emit a closed entry with classifier $M_i$ for a fact or $M_i→M_j$ for an implication. Its proof uses the canonical inhabitant $λ(\_:𝒰_j).\,𝒰_0$ of the result label. An implication also abstracts over its premise. Even axioms with identical statements retain distinct slots, so choosing the second proof remains observable under an arbitrary interpretation. [Prefix writer](tagged.mjs)

In the rest of the certificate a closed proof starts with an earlier fact. A unary lemma may also start with its local premise. Each following `Use` applies an earlier one-premise axiom or lemma. The MM0 compiler walks the original proof path, writing each live lemma once. The public reader identifies the permitted constructors, the kinds of the cited entries and the final public statement. The stock checker verifies the file, including the match between the input label of each `Use` and the preceding proof. Together these checks establish the named MM0 entailment for every interpretation of the atoms and axioms. [MMB replay and emission](ground.mjs) · [Public checker](../check-certificate.mjs)

**The public check is essential.** For any atom one can write its label’s canonical inhabitant directly as the final entry. The stock checker correctly accepts that closed PTS-rk term. The relative reader rejects it because a ground conclusion must be obtained from a premise or cited fact and rules. Conversely, the instruction sequence for taking the right branch of a diamond and applying the left branch’s last rule has the permitted shape. The stock checker rejects its mismatched labels. The regression suite checks both cases. [Negative controls and distinct diamond realizers](../tests/explicit.mjs)

Rocq proves that the stock judgment on an admitted instruction tree determines a typed trace over the original atom identifiers. Replacing the labels by arbitrary PTS-rk types yields the same tree of applied axioms and a derivation in the original `Typing.typ` relation. Induction over the checked file interprets each derived lemma in order. Only the public axioms need realizers from the model. In particular this covers diamonds, cycles, duplicate axioms and lemmas that discard their premise. The theorem relates parsed files to models. Refinement of the JavaScript parser and both stock byte checkers to their Rocq judgments remains open. [Reflection, file induction and original typing](../rocq/theories/mm0_compiler/explicit/Tagged.v)

## Size and work

Let $A$ count the public axiom entries, $R$ the emitted theorem rows, and $q$ their retained facts, local premises and calls. Source declarations pay for $A$ and $R$. Each row has one retained path because each call takes at most one premise. A reference to an earlier lemma ends at that lemma’s slot. Thus $q$ is bounded by the original proof instruction count, including proofs with saved values. On the word RAM, each label contains a constant number of constructors and one rank word. All literal annotations and statements are bounded independently of the size of the source theory. [Trace and entry costs](../rocq/theories/mm0_compiler/explicit/Ground.v)

With canonical XPR7 fields of up to 16 bytes, the complete file occupies at most **$52+105A+17q+83R$ bytes**, and every statement occupies at most **41 bytes**. With the current public reader’s 255-atom limit, the rank needs at most two bytes and the largest possible statement is **13 bytes**. These bounds include the entire axiom prefix. They give $n=O(N)$ and $m=O(M)$ for the original MMB measures. For this fragment $m$ is actually $O(1)$ in words. The public pin scans the prefix and suffix linearly, and each target citation rereads a bounded statement. This gives linear record-machine checking work and linear checker space. Source authentication and reading the textual specification retain their own costs. [Checked whole-file counting theorem](../rocq/theories/mm0_compiler/explicit/Tagged.v) · [Checker work model](../rocq/theories/ExplicitPTS/FileCosts.v)

The 64-atom source is 3,007 bytes and its largest deduplicated statement is 14 bytes. It runs 383 MMB instructions and reads 379 bytes of theorem unifiers at calls. The target makes 63 `Use` calls, each citing an 11-byte implication. At 255 atoms the source runs 1,529 instructions and the target makes 254 calls with a 13-byte maximum statement. [Measured instruction and byte counts](measurements.tsv)

Interpreting the 2,074-byte relative certificate in the original 64-atom public telescope produces an 85,261-byte stock XPR7 proof with a 970-byte statement, byte-for-byte identical to direct compilation in the `nonbinding` profile. A recipient requiring that literal standalone theorem can use the interpreted file. Shipping both files costs 87,335 bytes. The per-statement bound above applies to the relative export. [Alternative closed iterator theorem](abstract-chains.md)

## Run the recipient and interpreter

With `build` and the 64-atom fixture `d` from the [chain example](abstract-chains.md#reproduce-the-64-atom-case), run the following from the repository root. The named recipient and interpreter take the public MM0 specification and the certificate. Neither requires the MMB proof.

```sh
node mm0-compiler/compile.mjs "$build" "$d/chain.mm0" "$d/chain.mmb" last \
  "$d/relative.xpr" wasm tagged-unary explicit
node mm0-compiler/check-certificate.mjs "$build" "$d/relative.xpr" \
  --public "$d/chain.mm0" last tagged-unary
node mm0-compiler/explicit/instantiate-tagged.mjs "$build" "$d/chain.mm0" last \
  "$d/relative.xpr" "$d/original.xpr"
node explicit/tools/run.mjs check < "$d/original.xpr"
```

For the exhaustive comparison, build both checker kernels with `bash explicit/tools/build-kernels.sh`, then run the following. Pass the fixture directory printed by the first command to the second. Rocq independently generates the full XPR7 field stream for each of the 255 input sizes. The suite also distinguishes two paths to the same diamond conclusion by giving their axioms different realizers, and checks that a cycle used twice and the second of two equal axioms survive interpretation. [Fixtures and negative controls](../tests/explicit.mjs) · [Extracted writer](../rocq/theories/mm0_compiler/explicit/Tagged.v)

```sh
EXPLICIT_CHECKER_JAR="$PWD/explicit/_build/kernels/kernels.jar" \
  node mm0-compiler/tests/explicit.mjs "$build" --series --all-chains
bash mm0-compiler/tests/check-explicit-rocq.sh "$fixtures"
```
