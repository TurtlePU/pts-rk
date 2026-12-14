# Checkpoint 1: admission boundary and dependency correction

The joint native history and its low Boolean package address conditional
preservation. They do not by themselves establish availability of a successful
history. This distinction is mathematical, not merely a missing callback.

The semantic obstruction was already proved in
`ApplicationInvariantPilot.normal_children_not_normalizing_application`.
The new result connects that known boundary to the CURRENT positive-certificate
checker and stratified producer: it is not a new general impossibility theorem.
The old `ConversionInvariantPilot` also already proves external transport of
normal reducts through arbitrary checked equality detours; its native PTS
internalization remains open and should be reused, not reproved semantically.

`PositiveNormalizationAdmissionBoundary` proves, uniformly over every worker
stage and every positive output certificate, that delta delta fails despite
both delta inputs passing the positive normalization checker. The definition
uses the original annotated term delta = lambda x:U0. x x. Its positive
certificate is constructed explicitly. `every_stage_rejects` excludes every
stage, `omega_not_checked` excludes every positive certificate, and
`no_stage_selector_suffices` excludes every input-dependent stage choice.
Consequently the proposed admission implication based only on the two low
normalization checks is false. The existing source filter excludes the loop;
`original_source_excludes_loop` checks that this example is not a counterexample
to admission of accepted original source certificates. This does not prove
checkpoint 1 or goal 5 impossible.

## What original-source admission actually uses

The canonical `PositiveNormalizationSourceCoverage.produce_succeeds` first
obtains the original typed function and argument via certificate_sound. It
uses context well-formedness and type regularity to obtain formation of the
LITERAL product, then formation_budget_sound to bound its grade.

Inside `PositiveNormalizationStratified`, three specific facts must survive
native internalization:

* selected_classifier_grade identifies the selected variable's classifier
  grade using original lookup, weakening and type stability;
* application_classifier_bound retains a grade for the actual instantiated
  dependent result, using substitution and conversion;
* lambda_inputs_bounded derives the STRICTLY smaller annotation grade from
  literal product formation and product conversion injectivity.

The selected-application branch additionally transports original context
well-formedness, function typing, argument typing and product formation through
annotated substitution. The lambda branch calls the smaller-stage substitute
worker on its literal body. These facts establish existence of a result; the
new guarded preservation consumers only transport its checking truth.

The prior roadmap placed context/classifier laws after native admission. That
order is incorrect for this producer. Move these particular laws into
checkpoint 1, before its admission claim. Keep only the additional laws used by
literal K(C) in checkpoint 2.

## Existing components to reuse

* `InternalContextLookup` already gives native literal-context lookup clauses,
  including the shift at index zero and each crossed extension.
  `ContextLookupCodes` and `ContextLookupRealization` prove exact standard
  original Context.index agreement and construct standard witnesses. The
  source-certificate context representation is distinct from literal contexts;
  its internal extraction/typing bridge is still needed. The occurrence-context
  operations in `ResourceContextOperationsNative` are not that bridge.
* `ResourceCarrierBridge.down_typed`, `down_pair_beta` and `transport_typed`
  already move branching codes and generation to the older carrier. Reuse this
  bridge for existing lookup primitives; do not assume an arbitrary-inhabitant
  inverse or silently identify the two carriers.
* `ResourceSourceSubstitution` and its consumers already encode annotated raw
  substitution. What is missing here is original-source typing/classifier
  preservation and admission, not another definition of raw substitution.
* `CheckerSourceGraph` already separates source, step, equality, checking and
  context provenance, with external agreement and coverage. Its own header
  explicitly leaves decoding, original Context.index and substitution at the
  external boundary. These Rocq graph theorems are not native PTS soundness.
* `ConversionInvariantPilot.equality_code_normal_reduct_transport` already
  handles arbitrary accepted equality detours externally. Internalize its
  actual transport/strip law; pairwise agreement of completed outputs is
  insufficient and was already proved non-transitive.

## Exact next theorem boundary

At the external level, the required application statement is already
`ApplicationCorrect r (apply_at r)`: well-formed original G, original
G |- f : Pi A B, G |- u : A, literal product formation at s <= r, and
both positive input checks imply an actual returned certificate whose
application check is true. The native theorem must establish the analogous
implication for the specified coded source data and independent domain,
using internally derived source laws. Reusing this external Rocq Prop theorem
does not construct a native PTS inhabitant.

Once the original typing/formation premises and context well-formedness are
dropped, the counterexample rules out repairing the weakened
statement by a larger standard stage, an input-dependent stage selector, or
another successful-history preservation fold. It does not rule out a low
invariant whose content depends on the checked source certificate.

A repair must first specify the native source observation and type its
application/classifier case at the required motive rank. Then it must derive
its initialization from original certificate acceptance and its preservation
through actual lookup, annotated substitution and conversion. At present
neither a candidate satisfying these contracts nor its native constructor
proofs exist. Raising all Church-graph ranks or assuming a successful result
would bypass, rather than prove, those contracts.

## Rank budget for the next observation

Do not treat U4 as a proved ceiling on every possible state invariant. It is
both the current joint-history motive and the invariant sort in the accepted
continuation implementation. The bare continuation-rank calculation has room:
with C:U3, Gen(x):U6 and fixed R:U6, an invariant P(x):Uq with q <= 6 gives
`forall x:C. Gen(x) -> P(x) -> R` rank `max(7,q+1) = 7`; its endomorphisms
still have rank U8. This arithmetic suggests testing a source-sensitive
observation at rank 5 or 6 before imposing the current rank-4 choice.

That is a design allowance, not an already-typed generalized loop: the present
native terms literally annotate P at U4. PTS-rk has no cumulativity, so a new
rank-5/6 instance needs actual typing proofs. Nor does increasing this number
repair normalization-only admission or permit the U16/U18 checking/history
proofs to become state fields. Start with the actual source-sensitive
application/classifier clause and its required elimination laws, not another
parameterized iterator with the substantive laws left as arguments.

## Rank check for a mutual source relation

Inlining the raw source operations into one mutual Church relation is worth
distinguishing from raising the present graphs. In a signature whose fields
are codes C:U3 and whose recursive predicates have values in U4, each rule has
rank at most five and the complete Church fibre has rank at most six. This
calculation assumes that ALL auxiliary premises are in the same signature;
retaining an existing high graph as a field invalidates it. Such a fibre would
fit the proposed rank-six continuation allowance. This is a rank calculation,
not a formalized new source signature or an admission proof.

The first contextual substitution law still needs more than that calculation.
After opening an output algebra P:C->U4, even the schematic pointwise premise
`E = forall x:C. P x` has rank four. This is a rank test, not a proposed
semantic environment. Generalizing a fold over such an E requires the
motive `E -> P t`, which has rank five, not four. The already checked
`InvariantObstructions.implication_fits_motive_iff` gives this exact failure:
the domain rank must be STRICTLY below the motive rank. Raising this mutual
signature's motive to five makes its recursive Church fibre rank seven and
loses the present continuation budget. Opening the output algebra alone does
not fix the same-rank environment assumption.

This excludes that direct generalized-environment proof, not every mutual
encoding. A useful repair must specify a lower-rank context observation or
otherwise avoid this premise in the motive, and prove the actual variable and
binder clauses. No such clauses have been obtained here. Do not replace the
missing source/classifier laws with the mere existence of a low signature.

## Checked source data as a possible state invariant

A more concrete candidate would retain the literal source-context and typing
certificate codes, their checking answers, and the classifier/grade codes in
each worker configuration. Low canonicality and truth guards can describe the
answers. The unresolved part is their connection to those particular source
codes: the transition must compute or derive the actual original checking
result after lookup, weakening, annotated substitution and conversion. Merely
adding another Boolean known to be true does not retain that connection.

The present joint histories contain positive-normalization checking and raw
source-operation guards, not this original-source typing certificate transport.
Implementing it needs the actual source-checking clauses and transformations,
with their native truth-preservation proofs. The external proof of
ApplicationCorrect cannot serve as one of these methods. This candidate has
not supplied the missing methods; it remains a possible repair, not an
established invariant or another impossibility claim.

## Constraints on the repair

Do not place successful output, normalization, table correctness or an
application-totality callback inside the admitted domain. Do not replace the
original typing judgment by an auxiliary checker judgment. A native source
relation with independent low observations needs proved lookup, annotated
substitution and conversion laws. It must also respect accepted equality
detours with untyped, non-normalizing intermediates; the existing
InvariantObstructions.detour_typing_accepted forbids demanding normalization
of every raw field of an accepted source certificate.

A complete high checking/history proof cannot silently be used as a U4
invariant: the existing product-rank and graph-premise calculations in
InvariantObstructions apply. Opening the output algebra works for the new
endpoint consumers, but does not construct the missing source-sensitive
admission observation. A suitable stratified low observation or another
explicit internalization of the original typed descent remains open.

This is a blocker for completing checkpoint 1 from the CURRENT low
normalization invariant, not a global impossibility theorem. Generic
continuations, successful-history constructors, and external standard
realization do not discharge that obligation.
