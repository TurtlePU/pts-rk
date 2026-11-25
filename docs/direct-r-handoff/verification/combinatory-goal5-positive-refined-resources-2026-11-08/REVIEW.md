# Independent resource review

2026-11-08. Read-only mathematical review of the literal workers and the
sharper-output direction. This records proposed next contracts, not an internal
soundness proof or an execution lower bound.

## What the output bounds establish

The accepted stage-zero substitution product bound and stage-one application
bound concern serialized returned certificates. The new
`PositiveNormalizationSubstitutionOutput.substitution_bilinear_callback`
derives the normal/atomic/step bounds `(4*|du|)^|d|` from the concrete
bilinear callback contract. Its stage-one specialization covers every cutoff
and raw option result, assigning zero size to failure. The proof uses the
actual child certificates passed to the callback; no accumulated child history
is passed back as input size. Source checks and typing are unnecessary for
these output estimates. They do not yet bound a complete execution.

Naively iterating upper envelopes remains inconclusive. An exponential
application result cannot necessarily be reused as an equally expensive
operator. In particular, a ground duplicator can produce a large neutral
tree; applying that tree need not duplicate again. Church-style iterators
are a plausible stress test, but ordinary beta-normal-form equations alone
do not establish success of these stage-limited workers. One must prove a
family closed under the **actual returned expansion certificates**, whose
bodies retain old expansion and annotation evidence. No such uniformly
successful raw family giving an unaffordable tower lower bound is established
here. Neither a coarse recurrence nor finite examples justify that claim.

## Original classifier information that must survive

In [Stratified](../../../../theories/self_consistency/PositiveNormalizationStratified.v),
`AtomicSpec`'s normal-result branch retains an original formation judgment
`G |- T : U_s`, with `s <= r`. The key existing declarations are
`selected_classifier_grade`, `application_classifier_bound`, and
`lambda_inputs_bounded`. When the callable classifier is a product, its
domain grade is strictly below the product grade, while its result grade may
equal that grade. Original substitution and conversion preserve these facts.
The rule `U_i : U_0` does not invalidate this argument: product inversion and
sort uniqueness are applied to the actual classifier, not to a syntax label.

A quantitative refinement should retain this classifier-sensitive information
through the existing `NormalSpec`/`AtomicSpec`/`StepSpec` induction. Scanning an
`NExpand` preserves the function classifier; reaching `NLambda` permits the
body substitution at its **actual domain grade**. Expansion-history payload
and active body data need separate accounts. Merely replacing the conservative
stage by a smaller number does not prove a useful bound: the outer head spine
can keep the same result grade, and past expansion certificates are still
traversed and copied by the literal worker.

## Next joint contract

For the existing `Execution.workers_run`, bound together: returned certificate
size, the peak size of actual term/target fields, main-call count, and declared
primitive charge. Derive history volume by summing frame fields, and serialized
history size through the accepted codec theorem. Keep every `None` branch.
Do not use history volume as a callback input cap or assume an output checker
result. Native transformed-subject and auxiliary-proof witnesses require
additional construction and bounds.

Stage zero is a concrete base for this contract. Its substitution traversal is
structural in the input certificate; its only application callback rejects.
The replacement term stays fixed under binders while the cutoff increases.
`SyntaxBounds.witness_target_encoding` bounds one actual successor cubically;
`encoding_subst_at` and `subst_at_costed_bound` bound literal arbitrary-cutoff
substitution and its declared charge. The new `CallBounds` already bounds
stage-zero substitution and stage-one application calls by the source
certificate size, and stage-one substitution and stage-two application calls
by `(4*|du|)^|d|`. These cover raw failures and eager sibling calls; witness
target work belongs to the separate primitive charge.

A proposed, **unproved** peak estimate starts with a base `B >= 2` covering
initial syntax, scope, cutoff plus `|d|`, and certificate sizes. At most `|d|`
successor steps along a stage-zero path suggest the subject cap
`B^(3^|d|)`. Apply the existing local polynomial `P` to include actual
substitution fields and primitive operations, then multiply a verified local
cap by the proved call bound for accumulated charge and volume. Constants,
all frame fields and each failure branch still require a joint proof. This
avoids iterating cumulative history as a callback input. Stage-one application
then follows its one expansion spine and one stage-zero substitution;
stage-one substitution uses the already proved exponential returned-data bound.

Successful stage stability is a useful companion, not a replacement for this
joint analysis. The new
[StageWork](../../../../theories/self_consistency/PositiveNormalizationStageWork.v)
now proves exact output, stage-erased full history, `main_calls` and
`primitive_charge` agreement for every successful run when its stage increases.
The proof needs no typing or checking premise. Its focused check passed with
all five assumption reports closed; fresh acceptance remains separate. This
transfers actual work from a successful original formation grade to the
executable budget. Stored numerical stage fields differ, so field volume and
peak are not equal without a separate overhead estimate.

The decisive follow-up should close this joint base and its classifier-sensitive
extension, then test the resulting recurrence against the independently
supplied tower contract. If higher-stage raw bounds remain excessive, use the
original formation-grade restrictions; do not declare the intended domain
infeasible solely from an upper bound. Defining independent `D` and `K(C)`,
native admission, the exact predicate/domain comparison and Hilbert/MM0
verification remain necessary.
