# Goal 5 takeover, 25 November 2026

## Move and verify the checkout

The proof sources are frozen at `ae3a0b124362d8c1884fadb74e208f001f2fef05`. The following evidence commit contains the passing integration receipt and 128 closed reports. Transfer the tip of `main` to include both. [Receipts](BUILD.md)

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
  theories/self_consistency/ArithmeticFusedOuterSourceHigh.vo \
  theories/self_consistency/ArithmeticFusedHigherFiringInterface.vo \
  theories/self_consistency/ArithmeticFusedSymbolicFiringExposure.vo \
  theories/self_consistency/ArithmeticFusedSymbolicClassifierCall.vo \
  theories/self_consistency/ArithmeticFusedHigherCalleeHistory.vo \
  theories/self_consistency/ArithmeticGuardedDevelopedGrades.vo \
  theories/self_consistency/WorkerTypedClassifierClock.vo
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

1. **Keep the selected firing live through its remaining rounds.** Start at `ArithmeticFusedSymbolicClassifierCall.at_selected`. The actual caller and the original lookup now produce the predecessor-cap row for the runtime substituted classifier, including a generated operand that still contains redexes. Upgrade this row to `ArithmeticUniformHistoryStamp.live A p d n new Zero` for `ArithmeticUniformHistoryNormal.fresh`. Supply the allowed site and discharge `ArithmeticUniformSweepProvenance.rules.compare` and `.copy` from original and callee occurrences at subsequent generated contractions. `ArithmeticUniformContractumSupply.fresh` already constructs the ranked substitution with binder guards. The native `WorkerTypedClassifierClock.expose` establishes the intended physical bound. [Selected firing](../../theories/self_consistency/ArithmeticFusedSymbolicClassifierCall.v) · [Live history induction](../../theories/self_consistency/ArithmeticUniformHistoryNormal.v) · [Original provenance fields](../../theories/self_consistency/ArithmeticUniformSweepProvenance.v)
2. **Connect grades, then close both source endpoints.** `ArithmeticFusedHigherCalleeHistory.at_row` already derives both readbacks and their grades when the row contains the actual replacement. For a different, generated operand, use the live history from item 1 or its independently observed normal prefix. `ArithmeticGuardedDevelopedGrades.components` compares separately terminating domain and codomain readings and transfers the binder context. Apply the matched prices in `ArithmeticRankedSweepBeta.contract`. On the captured-typing branch, transport the original declaration map down the full retained lambda path, use `ArithmeticFusedSymbolicDeclarationSite.extension` at each binder and resolve lookups below the deleted index; finish the selected and older variables and the remaining applications. Recover the original subject and classifier digits and discharge both premises of `ArithmeticFusedOuterSourceHigh.derive`. The original reserve is 16,384 tower rows. A physical suffix of length k uses the proved window 26k+155. [Callee row and independent prefix](../../theories/self_consistency/ArithmeticFusedHigherCalleeHistory.v) · [Independent component comparison](../../theories/self_consistency/ArithmeticGuardedDevelopedGrades.v) · [Retained declarations](../../theories/self_consistency/ArithmeticFusedSymbolicDeclarationSite.v) · [Sweep pricing](../../theories/self_consistency/ArithmeticRankedSweepBeta.v)
3. **Check the EA result and carry out Step 3.** Check a closed proof at the exact Step 2 type above, run the fused audit and compare with pristine upstream. Construct the finite deduction in first-order H, translate it through the specified interpretation J, and check a concrete closed term at the exact original annotated PTS type. [Checker sentence](../../theories/self_consistency/ArithmeticCutCheckerTrace.v) · [Interpretation specification](verification/combinatory-goal5-explicit-source-2026-11-13/INTERPRETATION.md)
4. **Carry out Step 4 on that witness.** Quote the term, type and actual PTS typing derivation, apply the established Hilbert correspondence, export the MM0 proof and check the binary independently. The combinatory note's earlier Goal 4 is already complete. [MM0 correspondence](../../theories/CombinatoryLogic-rk/mm0/MM0OriginalCompleteness.mm1)

A type-only bound on the *sequential* head length is false. The checked example substitutes a closed typed identity into a normal family at fixed grade. All head paths have prescribed length k, whereas one greedy sweep exposes the product. Counted exposure therefore supplies a sufficient branch. For the general physical deadline, use the stamped parallel argument. [Typed counterexample](../../theories/self_consistency/WorkerTypedHeadClock.v)

## Prompt for the receiving Codex instance

> Read AGENTS.md, docs/direct-r-handoff/STEP2-TAKEOVER.md and the newest STATE, DECISIONS and BUILD entries. Resume Goal 5, Step 2 from this commit. Start at ArithmeticFusedSymbolicClassifierCall.at_selected. Upgrade its predecessor rank row to ArithmeticUniformHistoryStamp.live for ArithmeticUniformHistoryNormal.fresh, discharging compare/copy at subsequent generated contractions. Use ArithmeticFusedHigherCalleeHistory.at_row and ArithmeticGuardedDevelopedGrades.components for the callee comparison, finish the two high-grade source endpoints, and obtain derives [] ArithmeticCutCheckerTrace.consistency. Preserve the checker, the double-tower cut, the original source rules and their fixed budget. Run the focused checks and independent audit. Record the exact first remaining obligation when stopping.
