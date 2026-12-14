# Next contract: realization, native assembly and iteration

The joint graph and its consumers are the present milestone. The producer
contracts below are **unproved obligations**, not consequences of graph
formation or of its endpoint/validity consumers. All source API names below
refer to `theories/self_consistency/`.

## Standard external producer

Use exactly the input hypotheses of
`ResourceSubstitutionTransform.walk_subst_at` / `WalkProperty`:

```text
M : Term nat (S (k+n)),  u : Term nat n
infer s M d = Some (G,A)
Inputs s u (selected_types k G) qs Ds
suffix : list code
```

Construct a proposed `standard_walk_realization`, mutually with its argument
list companion, returning `out,H,p,p′,need,h` and the literal equations

```text
walk k M d (qs ++ suffix)
  = Done out (combine (selected_types k G) qs) suffix
infer s (subst_at k M u) out = Some (H,A)
splice k G Ds = Some H
Typed ε h (WalkAt
  s u k (lift_term k u) M (subst_at k M u)
  d (qs ++ suffix) out (combine (selected_types k G) qs) suffix
  G H A p p′ need)
```

Here `WalkAt` denotes the actual closed application of
`ResourceSubstitutionWalk.graph false`, with all raw indices quoted by
`BranchingCarrier.quote`: terms by `encode_term`, numbers by `encode_nat`,
contexts by `ResourceContextOperations.encode_context`, streams by
`ResourceSubstitutionListsRealization.list_code`, and logs by its `log_code`.
The three residuals are native expression programs of type
`InternalComparisonFolds.expression`. The companion uses
`graph true`, retains the expected type list, and follows
`ResourceSubstitutionTransform.walk_list_preservation`.

The construction must follow the same mutual traversal as the existing
worker proof. Obtain each consumed replacement's native base Analysis and
one literal residual valid at **every** binder depth from
`ResourceAnalysisLiftChainCoverage.standard_iteration_realization`. Equal
labels retain separate supplied proofs and separate occurrence positions.
No acceptance or Analysis is required for the unused suffix; when `qs=[]`,
no resource Analysis of the replacement is required either.

`need` is the **traversal-shaped** expression: selected leaves use the chosen
replacement residual; constant/other/nil use `E.True`; lambda passes through;
application/cons use `E.Both`. It is not literally a flat right-associated
list conjunction. Retain an external provenance tree whose ordered opaque
replacement leaves are precisely the consumed slots, and prove the evaluation
law for that tree. Do not recursively flatten a replacement residual itself.
The source, target and `need` programs are typed; their evaluations are true
under the accepted-input hypotheses, with literal beta equations
`app InternalComparisonFolds.evaluate r =β GuardedTables.point true` for
`r = p,p′,need`. Apply the actual
`ResourceSubstitutionWalkEndpoints.endpoint` and
`ResourceSubstitutionWalkValidity.forward` programs to the constructed `h`,
including their original typing applications. Neither target Analysis nor
output Valid is a producer premise.

Reuse `ResourceSourceSubstitutionRealization.standard_typed` for annotations
and empty argument cases, `standard_projection_beta` for original substitution,
and `ResourceSourceSubstitutionCoverage.computed_scope_witness_typed` for the
computed substitution result. Construct numeric/index witnesses and actual context
and list operations; reuse `ResourceSubstitutionListsRealization.witness_typed`
and the `ResourceSubstitutionSplice` lemmas `splice_app`, `splice_bound` and
`splice_outer`. In particular `splice_bound` constructs fresh-binder
compatibility; it does not authorize arbitrary contextual beta preservation.
Add output/log/suffix folds and their constructor beta equations in this same
realization pass. Returning displayed output indices is not computation.

## Uniform native assembly: independent inputs and missing derivations

Standard Rocq witness construction is not one original-PTS producer. Before
choosing a source stage, write its full dependent result and induction motive,
including output indices, streams, compatibility and any existential packaging.
The existing `ResourceAnalysisNative.predicate` and `BranchingCarrier.gen_fields`
eliminate at U4. Neither their fibre ranks nor the new consumer's U5 motive
supply the required stronger elimination automatically.

The proposed input interface must provide, or independently derive:

- **Original syntax and scope.** Structured annotated input syntax for both
  `M` and `u`, with the actual cutoff/scoping bounds. This includes lambda
  annotations and erased application arguments. `BranchingCarrier.G` generates
  arbitrary raw trees; `Analysis` only stores annotation generation, and its
  argument nil clause stores only generation of the erased argument.
  `ResourceAnalysisScope.ScopeAt` lives through the old-carrier `down` bridge;
  `ResourceSourceSubstitutionCoverage.scope_quotation_typed` and
  `ResourceAnalysisRealization.raw_analysis_realization` do not make it
  a native C1 syntax destructor or supply arbitrary output scope.
- **Ordered input slots.** An actual list/prefix description, independent
  `G` evidence for opaque input codes, and one base
  `Analysis(s,u,q_i,D_i,A_i,p_i)` per consumed slot, with input acceptance when
  a forward-validity conclusion is required. The suffix needs data formation,
  not acceptance. Relate the prefix to the source's selected occurrences;
  do not assume a family of desired target analyses.
- **Classifier compatibility at the needed stage.** Source argument traces
  compare an inferred classifier with an expected label. Extract actual truth
  from accepted source residuals, then prove substitution/transport for that
  comparison at the assembly motive's rank. `Can₂` establishes canonicality,
  not truth or equality of raw classifiers. External
  `ResourceTyping.code_eqb_exact` may rewrite quoted standard indices;
  it is not a native arbitrary-inhabitant equality eliminator.
- **Constructed operation guards.** Produce `Succ`, reverse `Index.Lift`,
  zero-cutoff source lifts, annotation/erased-argument `Subst`, and the
  selected lift chains from input evidence. The existing
  `standard_iteration_realization` chooses standard residual programs; it does
  not build such chains from arbitrary supplied native Analysis. Derive the
  shared binder-bound list, both outer contexts and context/log append outputs
  by the operations themselves. Do not assume target-specific substitution
  tables, shared output-bound certificates, target generation or target Scope
  as a substitute for this construction.

A staged source graph is a candidate input representation, not an established
solution. Its full formation, constructor, equality-transport and assembly
ranks must be checked together; no old-Analysis-to-higher-stage coercion is
available merely from the current consumer theorem.

Same-stage re-entry is a separate design obligation. The
[rank calculation](RANK-REVIEW.md) rules out directly folding staged Analysis
into a first-class staged Walk and then recovering equally staged Analysis
in these literal Church schemas; existential output packaging adds further
rank. This limits that architecture, not every possible transformer. Investigate
an algebra-parametric producer that opens the target Analysis algebra before
source elimination, with independently computed output/log/suffix indices and
proved dependent compatibility. Check the complete producer and re-entry
motives together; any required padding must be explicit, without cumulativity.
The required capability is the native transformation with its exact outputs,
semantic conclusions and re-entry. A first-class Walk certificate need not be
an intermediate result if a fused algebra-parametric program supplies those
same conclusions directly. In that case the joint graph remains the checked
rule specification; do not impose extra packaging solely to preserve the
current presentation of the consumers.

## Iteration after assembly

Combine the exact producer/projection result with
`ResourceSubstitutionComputedBeta.accepted_contract_beta` and
`ResourceSubstitutionComputedHead.run_preserves`. Construct the generation,
scoping and compatible input evidence needed at the next supplied weak-head
step. Preserve exact ordered splices internally; the external closed-context
or permutation conclusions do not create a native exchange principle.
Short stream, malformed shape/list, unsupported product and unused stream
remain the worker's explicit error alternatives. Failure/revival and the
ordered-binder counterexample remain in force. This completes the proposed
merged remaining step 1 only after native assembly and schedule re-entry exist;
original-PTS adequacy, Bottom separation and the exact consistency inhabitant
are still later obligations.

For new implementation-only dependencies, use qualified references instead of
re-exporting nested module aliases. The current full kernel log shows repeated
checking of large imported structures and records the retained 2400s timeout;
avoid copying that cost into the next producer modules.
