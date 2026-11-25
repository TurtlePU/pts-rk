# Remaining work in stage 1

The full source rules, arbitrary-input checker, binary codec, derivation
reconstruction and constructive one-way six-rule translation are now checked.
Keep the original stage-1 exit criteria: the following obligations remain.

1. **Resolve the literal target comparison.** Instantiate the chosen composite
   interpretation with actual formula translations, including its domains and
   predicates. Specify the native intermediate `K(C)` and check the ranks of
   the required one-way domain/predicate comparison statements. The
   [interpretation analysis](INTERPRETATION.md) explains why the existing
   interpretation of R cannot silently stand in for this composite. Complete
   the comparison proofs before final assembly, as the roadmap requires.
2. **Arithmetize the exact checker.** Give a predicate-only bounded trace formula
   `A(p,w)` and prove its standard agreement with
   `ExplicitBinaryProofs.proof_of_bottom`. Keep all witnesses in
   `C = forall p,w. not A(p,w)`. Do not replace A by a stronger admission test or
   an asserted soundness condition. The present Rocq Boolean definitions alone
   do not supply this formula or an EA deduction.
3. **Prove the quantitative compiler comparison.** Bound the actual
   `translate_number` output, with all copied classifier/context certificates,
   in terms of the original binary length. The raw-tree bound does not establish
   `N <= L` for that output. If a polynomial N-bound is unavailable, prove the
   actual sufficient tower-height inequality. A possible refinement separates
   returned-subject size from input-certificate size in
   `PositiveNormalizationSourceOutputResources`; it would also need a small
   finite support bound for the compiler's generated rank labels. Neither
   refinement is presently proved.

Then resume stage 2's source-sensitive application/substitution experiment.
Stages 2–3 still form the old checkpoint 1; stage 4 closes the literal
restricted sentence; stage 5 transfers it to the exact target and exports it
through the completed Hilbert/MM0 infrastructure. Goal 4 remains complete.
No new native soundness or internal consistency theorem is claimed here.

Next exact read:

```sh
cat docs/direct-r-handoff/verification/combinatory-goal5-explicit-source-2026-11-13/INTERPRETATION.md
```

For incremental work on the compiler, reuse the hash-checked feedback workspace:

```sh
python3 _build/consistency-stage1-20261113/feedback.py compiler-next ExplicitCertificateCompiler
```

Choose a new attempt label and build immediately after a meaningful edit.
The [acceptance record](acceptance/final.json) describes the exact frozen version;
a later source change requires its own verification.
