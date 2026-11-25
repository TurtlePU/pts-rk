# Internal consistency proof — takeover on 25 November 2026

## What the next proof must produce

Goal 5 of the combinatory note asks for a closed, original annotated PTS witness of a specified consistency sentence and its Hilbert/MM0 realization. Step 1 fixed the concrete proof checker, its arithmetic sentence and its compiler bounds. Step 2 seeks the following closed deduction in elementary arithmetic. `derives` is the project's object-language deduction relation. [Checker and cut](../../theories/self_consistency/ArithmeticCutCheckerTrace.v) · [Full roadmap for Steps 1–4](../../theories/self_consistency/README.md)

```rocq
derives [] ArithmeticCutCheckerTrace.consistency
```

**Step 2 is open.** Thirteen of the sixteen original source rules are unconditional. Normalized application, its congruence and beta depend on the positive-lambda endpoints. The following theorem already combines the two remaining interfaces with all earlier rule proofs and Bottom separation. An assumption report for this theorem checks the implication displayed here. [Literal assembly](../../theories/self_consistency/ArithmeticGuardedSourceCut.v) · [Beta premise](../../theories/self_consistency/ArithmeticGuardedBetaCases.v)

```rocq
ArithmeticGuardedSourceCut.derive :
  ArithmeticGuardedSourceCut.remaining ->
  ArithmeticGuardedBetaCases.remaining ->
  derives [] ArithmeticCutCheckerTrace.consistency
```

## Where to resume

There are two source inductions in the rank-one construction. The first replays the saved rank-zero source at a fixed worker. Its product, lambda and application branches now cover the actual finite source matrices. In the fifteen-variable application clause the function, argument, domain, open codomain and computed classifier all use their own earlier rows. The dependent substitution and the reduction count survive every graded insertion and the ordinary terminal insertion. The previous observer input can fall short even at the physical prefix. The revised prefix reserves `tower 558 (ReentryCarrier.target x)` and funds replay there. The comparison with the original total cut is still due. [Three remembered branches](../../theories/self_consistency/ArithmeticFusedFramedComplete.v) · [Physical funding](../../theories/self_consistency/ArithmeticFusedFramedPaid.v) · [Old bound](../../theories/self_consistency/ArithmeticFusedIndexedApplicationLegacy.v)

The outer induction ranges over the original sixteen-coordinate frame. Sort and variable are supplied by the existing dispatcher. Both outer binder branches now use the actual earlier source premises at grades `g` and `S g`. The single-substitution entry chooses its funded window. `ArithmeticFusedOuterRun.run` consumes a `critical` argument for the remaining structural cases. Its application field is the first unfinished piece. [Dispatcher](../../theories/self_consistency/ArithmeticFusedIndexedMemoryDispatch.v) · [Outer binders](../../theories/self_consistency/ArithmeticFusedOuterBinderBranches.v) · [Single entry](../../theories/self_consistency/ArithmeticFusedOuterSingle.v) · [Outer induction](../../theories/self_consistency/ArithmeticFusedOuterRun.v)

1. **Build the outer application at the original matrix.** Start at the actual normalized application view in the dispatcher and specialize the strictly earlier rows to the five source premises. Extract the concrete compact subject and classifier rows used by the caller at its shorter window. For a neutral head, construct the `joined` observation demanded by `IndexedNestedNeutralApplication.point` from those rows and the common readback. For a contracted head, expose the stored environment, original formation and returned body. Use `IndexedNestedClassifierPhysical.matched` to identify its dependent result type with the actual caller's substituted type. Construct the caller's `joined` and its typed point from operational evidence. Keep the source row, window, table and price fixed across the identifications. The nested-return theorem already consumes three strict child observations and expects a parent joint in its signature. Make that joint a conclusion of the surrounding construction. [Earlier rows](../../theories/self_consistency/ArithmeticFusedOuterEarlier.v) · [Computed head](../../theories/self_consistency/ArithmeticFusedIndexedNestedApplication.v) · [Neutral joint](../../theories/self_consistency/ArithmeticFusedIndexedNestedNeutralApplication.v) · [Classifier comparison](../../theories/self_consistency/ArithmeticFusedIndexedNestedClassifierPhysical.v)
2. **Export rank one.** Combine the application field and the two binder fields into the actual `critical` family. Invoke the source induction at the chosen single-substitution entry. Produce both the argument and readback endpoints for arbitrary original positive-lambda inputs of grade at most one. Include the hidden classifier, both endpoint tables, and the physical readback cost when checking the available space. [Argument endpoint](../../theories/self_consistency/ArithmeticGuardedArgumentEndpoint.v) · [Readback endpoint](../../theories/self_consistency/ArithmeticGuardedReadbackEndpoint.v)
3. **Handle symbolic grade and price the composed run.** Produce each linked pair of original typing rows and its term and classifier histories. At a newly exposed lambda the grade drops. At an equal-grade literal lambda recurse on a strict premise of the original least-typing derivation, including the classifier. Construct the predecessor and its bounds before each successor call. Bound both histories, all intermediate readbacks, worker tables and the revised replay price in the original 16,384-row-width tower. The mixed-chain theorem bounds the number of newly exposed lambdas once given the links. The existing 4,781-row estimate covers the established non-lambda route. [Mixed chain](../../theories/self_consistency/ArithmeticGuardedMixedChain.v) · [Equal-grade return](../../theories/self_consistency/ArithmeticGuardedReturnPlateau.v) · [Original reserve](../../theories/self_consistency/ArithmeticGuardedSourceReserve.v)
4. **Close Step 2.** Construct the two unrestricted `remaining` values and apply `ArithmeticGuardedSourceCut.derive`. Inspect the literal empty-context judgment, run a fresh recursive kernel and pristine-assumption audit on that result, and record the new public theorem. The rule count measures coverage only. The unpriced symbolic recursion prevents a reliable effort percentage or finish time.
5. **After Step 2.** Step 3 needs a finite checkable deduction of the translated sentence in first-order H, the transfer to the specified interpretation through H below omega, and a concrete closed annotated PTS typing derivation. Step 4 quotes that very term and type, replays the typing derivation in MM0, applies the existing Hilbert correspondence and independently checks the binary proof. The earlier combinatory presentation goal 4 is complete. Step 4 here concerns the future consistency witness. [Interpretation specification](verification/combinatory-goal5-explicit-source-2026-11-13/INTERPRETATION.md) · [Hilbert correspondence](../../theories/CombinatoryLogic-rk/mm0/MM0OriginalCompleteness.mm1)

## Reproduce on another computer

Use a full checkout of this branch. The independent verifier reads its pinned upstream ancestor from local Git history. Install the pinned OCaml 4.14.2, Rocq 9.2.0, Stdlib 9.1.0, Equations 1.3.2+9.2 and Dune 3.23.1 switch. The local checks also require GNU timeout. The proof and verification driver are in Git. Earlier machine-specific paths in archived commands are provenance. [Toolchain installation](../DirectR-CI.md#local-checks) · [Incremental checks](../../tools/README.md)

From the repository root, the focused incremental command for the open branch's immediate dependencies is

```sh
bash tools/check-rocq-dev.sh \
  theories/self_consistency/ArithmeticFusedOuterBinderBranches.vo \
  theories/self_consistency/ArithmeticFusedIndexedNestedApplication.vo \
  theories/self_consistency/ArithmeticFusedIndexedNestedNeutralApplication.vo \
  theories/self_consistency/ArithmeticFusedIndexedNestedClassifierPhysical.vo
```

For the canonical integration alias and the independent recursive check, run

```sh
DIRECT_R_STAGE_SECONDS=3600 bash tools/check-rocq-dev.sh @theories/self_consistency/fused-consistency-audit
python3 tools/check-step2-handoff.py --revision HEAD --jobs 4
```

The Python command uses fresh directories and reports their location. It rebuilds the committed source closure, checks the named public declarations, recursively verifies the compiled objects with VM checking and compares the complete assumption context to a freshly built pristine upstream Ranks. The committed manifest selects the frontier. The archive also records the larger preceding milestone. [Audit declarations](STEP2-AUDIT-ROOTS.txt) · [Build and evidence](BUILD.md)

### Prompt for the next Codex instance

> Read AGENTS.md and docs/direct-r-handoff/STEP2-TAKEOVER.md, then the newest STATE, DECISIONS and BUILD entries. Resume Goal 5, Step 2 from this commit. Start with the outer original normalized application field of ArithmeticFusedIndexedMemoryDispatch.critical. Derive the actual compact subject/classifier joint in each head case and instantiate the checked strict child observations. Combine it with ArithmeticFusedOuterBinderBranches.product and .lambda, then export both rank-one endpoints. Continue along the numbered roadmap. Preserve the original checker and cutoff. Run focused builds as you go and fresh kernel and pristine-assumption checks at each claimed milestone.
