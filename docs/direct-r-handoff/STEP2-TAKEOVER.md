# Goal 5 takeover, 26 November 2026

## Current proof boundary

Step 2 is open at 13 of 16 rules. Resume the copied application whose result first becomes a lambda after later sweeps. The immediate-lambda reading, signed-neutral operator, initial paid classifier history, and the located selected application are checked. Carry each intervening application through `ArithmeticFusedOccurrenceCopySpineFold.through` and compare the dependent result against its actual codomain trace. The exact two outer conclusions are `application_above_one` and `beta_above_one`. [Current state](STATE.md) · [Build evidence](BUILD.md)

A saved proof attempt for composing a nondependent captured result is available as [ResultCaptured.v.txt](verification/combinatory-goal5-fused-soundness-2026-11-19/milestone84/ResultCaptured.v.txt). Its last canonical error was a tactic syntax error at line 31. The independently checked building blocks are `ResultIndependent.at_calls`, `ResultOriginal.at_application` and `ResultPoint.physical`. The general dependent case remains open.

## Move and verify the checkout

The 26 November shutdown commit carries the sources, Dune registrations, note, PDF, verification results and this guide. Use the sender’s printed Git hash to identify it.

On the sending computer, run the following from the repository and keep the printed commit hash.

```sh
git rev-parse HEAD
git push origin main
```

On the receiving computer, fast-forward an existing checkout.

```sh
git switch main
git pull --ff-only origin main
git rev-parse HEAD
```

For a new checkout, use `git clone https://github.com/akuklev/pts-rk.git` and `cd pts-rk`. The receiving hash must match the sending hash. All required proof sources, registrations, the note and the replay driver travel in Git. The pinned toolchain and build caches are local to each computer. The toolchain instructions give the opam switch and its exact package versions. [Environment](../DirectR-CI.md)

Start the focused replay and the independent audit in distinct build directories.

```sh
bash tools/check-rocq-dev.sh \
  theories/self_consistency/ArithmeticFusedOccurrenceCopySpineArrival.vo \
  theories/self_consistency/ArithmeticFusedPathDeclarationNestedSite.vo \
  theories/self_consistency/ArithmeticFusedSelectedResultPoint.vo \
  theories/self_consistency/ArithmeticDevelopedSignedNeutral.vo \
  theories/self_consistency/ArithmeticDevelopedIndexedRead.vo \
  theories/self_consistency/ArithmeticFusedOuterSourceHigh.vo
python3 tools/check-step2-handoff.py --revision HEAD --jobs 4
```

The Python driver exports the specified Git tree, builds all selected declarations, recursively runs the kernel checker with VM checking enabled, and compares the complete assumption footer with a fresh pristine upstream build. Its result and raw logs go in the directory printed at launch. The latest STATE and BUILD entries distinguish completed audits by revision from incremental checks on later sources. [Current state](STATE.md) · [Build receipts](BUILD.md) · [Audit manifest](STEP2-AUDIT-ROOTS.txt)

## Statement and proved cases

Goal 5 asks for a closed annotated PTS term at the specified interpretation of the concrete consistency sentence, followed by its Hilbert/MM0 realization. Step 1 fixed the checker, the sentence and its arithmetic bounds. Step 2 needs an object-language EA deduction of the sentence relativized to the specified double-tower cut. The exact remaining interface is

```rocq
ArithmeticFusedOuterSourceHigh.derive :
  ArithmeticFusedOuterSourceHigh.application_above_one ->
  ArithmeticFusedOuterSourceHigh.beta_above_one ->
  derives [] ArithmeticCutCheckerTrace.consistency
```

Thirteen of the sixteen original source rules are unconditional. Normalized application and its congruence share the first premise. Beta supplies the second. Both conclusions already hold at classifier grades zero and one. At higher grades the beta-source proof covers a neutral terminal argument, a rigid original child, and several functional cases, including selected grade two and leaf-bodied returned lambdas. A remaining actual beta firing has a binary lambda body, a physical suffix and its funded cursor. [Final assembly](../../theories/self_consistency/ArithmeticFusedOuterSourceHigh.v) · [Neutral endpoint](../../theories/self_consistency/ArithmeticGuardedJointNeutralRule.v) · [Binary-body reduction](../../theories/self_consistency/ArithmeticFusedHigherLeafCases.v)

At a selected inner application, the actual caller contributes its product and both original component grades. A superdevelopment from the source classifier to the runtime classifier preserves a counted head path to a product. A physical history of sufficient length exposes a literal product and both component suffixes. Two finite greedy readings related by a single superdevelopment agree on their normal endpoints and their numerical grades even when their lengths differ. The shifted telescope construction pays once in the original source envelope. [Caller and developed head](../../theories/self_consistency/ArithmeticFusedHigherFiringInterface.v) · [Physical exposure](../../theories/self_consistency/ArithmeticFusedSymbolicFiringExposure.v) · [Independent readings](../../theories/self_consistency/ArithmeticGuardedDevelopedNormals.v) · [Captured telescope](../../theories/self_consistency/ArithmeticFusedSymbolicOffsetCaptured.v)

## Remaining proof sequence

1. **Track the original typing occurrence through a generated call.** The selected predecessor now has a live lexical stamp. The source table supplies both children of each original application at consistent stamps, and follows its first physical copy. For later calls, connect the expected operator grades and the returned classifier grades from that same original occurrence through the unary history induction. The local firing theorem covers both possible roots and both copy origins. Carry the caller's read through each actual operand digit when the operand itself reduces. [Selected source and copy](../../theories/self_consistency/ArithmeticFusedSelectedSpineStart.v) · [Firing rule](../../theories/self_consistency/ArithmeticFusedOccurrenceCopyFiring.v) · [Classifier at any digit](../../theories/self_consistency/ArithmeticDevelopedOperandComparison.v)
2. **Connect grades and close both source endpoints.** The unary classifier request moves across a beta return. At a newly exposed application the operator occurrence supplies its own operand grade. Query reconstruction, source routing and the generated subtrees must establish the full live history. A later callee row can now be compared with the original product at any digit of its actual operand history. On the captured-typing branch the declaration map crosses the entire retained path. All three variable-index cases are proved. A variable operator's hidden product is priced from the original bound. For an application operator, use the original typing's dependent read and the normalized substitution of its argument in its codomain. Discharge its physical normalization or use direct atomic substitution when the replacement is neutral. The remaining captured application and formation cases must fit the designated checker even after nested calls. Then apply the matched product prices to the original subject and classifier histories and discharge both premises of `ArithmeticFusedOuterSourceHigh.derive`. The original reserve is 16,384 tower rows. A physical suffix of length k uses 26k+155 rows from its start. [Variable operator](../../theories/self_consistency/ArithmeticDevelopedVariableProduct.v) · [Application operator](../../theories/self_consistency/ArithmeticDevelopedApplicationHead.v) · [Occurrence deadline](../../theories/self_consistency/ArithmeticFusedOccurrenceCopyDeadline.v) · [Sweep pricing](../../theories/self_consistency/ArithmeticRankedSweepBeta.v)
3. **Check the EA result and carry out Step 3.** Check a closed proof at the exact Step 2 type above, run the fused audit and compare with pristine upstream. Construct the finite deduction in first-order H, translate it through the specified interpretation J, and check a concrete closed term at the exact original annotated PTS type. [Checker sentence](../../theories/self_consistency/ArithmeticCutCheckerTrace.v) · [Interpretation specification](verification/combinatory-goal5-explicit-source-2026-11-13/INTERPRETATION.md)
4. **Carry out Step 4 on that witness.** Quote the term, type and actual PTS typing derivation, apply the established Hilbert correspondence, export the MM0 proof and check the binary independently. The combinatory note's earlier Goal 4 is already complete. [MM0 correspondence](../../theories/CombinatoryLogic-rk/mm0/MM0OriginalCompleteness.mm1)

A type-only bound on the *sequential* head length is false. The checked example substitutes a closed typed identity into a normal family at fixed grade. All head paths have prescribed length k, whereas one greedy sweep exposes the product. Counted exposure therefore supplies a sufficient branch. For the general physical deadline, use the stamped parallel argument. [Typed counterexample](../../theories/self_consistency/WorkerTypedHeadClock.v)

## Prompt for the receiving Codex instance

> Read AGENTS.md, docs/direct-r-handoff/STEP2-TAKEOVER.md and the newest STATE, DECISIONS and BUILD entries. Resume Goal 5, Step 2 from this commit. Start at ArithmeticFusedSymbolicClassifierCall.at_selected. Upgrade its predecessor rank row to ArithmeticUniformHistoryStamp.live for ArithmeticUniformHistoryNormal.fresh, discharging compare/copy at subsequent generated contractions. Use ArithmeticFusedHigherCalleeHistory.at_row and ArithmeticGuardedDevelopedGrades.components for the callee comparison, finish the two high-grade source endpoints, and obtain derives [] ArithmeticCutCheckerTrace.consistency. Preserve the checker, the double-tower cut, the original source rules and their fixed budget. Run the focused checks and independent audit. Record the exact first remaining obligation when stopping.
