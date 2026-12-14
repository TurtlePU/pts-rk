# Goals 4 and 5: completion audit and work plan

30 October 2026. This audits the goals as stated in the introduction of
[CombinatoryPTS-rk.tex](CombinatoryPTS-rk.tex), including the MM0 requirement.
It incorporates the completed natural, normal and finite-fragment Agda work,
the accepted MM0 closed correspondence, and the native arithmetic bridge.
Acceptance claims below link to their exact independent verification records.

The subsequent [redundancy and direct-route review](CONSISTENCY-ROUTES.md)
answers the user's request to investigate a PTS-only approach. It identifies
an explicit low-rank certificate-validity pilot; the EA-first recommendation
below records this earlier comparison and is not a prerequisite for that
direct branch. Both retain their stated unresolved acceptance gates.

## Current acceptance: goal4 closed correspondence complete

[NativeLiteralCompleteness](agda/NativeLiteralCompleteness.agda) proves
`NativeTyping.Typ empty t A → Literal.Theory.Derives t A` and its compact61
counterpart, without a finite replacement, Readout or compiler premise. All42
finite domain-prefix positions now have actual original typings and exact
annotated forward reductions. S5 uses a proved support invariant excluding S5
atoms, so its replacement invokes only previously constructed programs.
Soundness gives the converse on actual derivations; the paired maps give
propositional existence equivalence at the identical closed subject and type.
The derivation type has only the six Hilbert rules, not a native-typing rule.
The final facade passes11.299s with `--safe`, zero warnings, and all486 dependency
hashes matching live. The unchanged fresh all876 check passes in1977s with zero warnings and exact copied/live hashes.
[Independent489-module audit](../../docs/direct-r-handoff/verification/combinatory-deduction-2026-10-29/alternative/LITERAL-COMPLETENESS-REVIEW.txt).

Actual MM0 slice44 is accepted: 228 module pairs, 2912 public theorems and
31,061 MM1 lines. Strict compilation, public signature joining and independent
mm0-c pass with zero warnings and the exact inherited PA26 axiom set.
The final `mm0OriginalReferenceExact` / `mm0OriginalCompactExact` theorems give
`ptsOriginalTyped 0 M A ↔ mm0Hilbert c M A` for `c=0/1`, respectively.
Source coverage constructs independent subject and classifier trees, and
whole bracket abstraction/source compilation constructs actual applicative
codes. A derived K13 compiler schema has a proved literal52 expansion; neither
literal Hilbert axiom predicate changes.
[Exact MM0 acceptance](../../docs/direct-r-handoff/verification/combinatory-deduction-2026-10-29/mm0/SOURCE-SLICE44.txt).

The native arithmetic bridge also passes fresh acceptance: eight modules,
295 exhaustive public declarations, 424 closed assumption reports and 25
compiled sources. Build/kernel/pristine build/pristine kernel take 22/12/3/6
seconds, all exit 0. The full kernel inventory equals pristine723cf2e, with
compiled/frozen/live hashes exact. Its literal numeric rules include operation
projection guards, scope, annotated binder operations, lookup and scoped
conversion; original typing has no added context well-formedness premise.
[Acceptance](../../docs/direct-r-handoff/verification/combinatory-deduction-2026-10-29/arithmetic-acceptance/RESULT.txt),
[final audit](../../docs/direct-r-handoff/verification/combinatory-deduction-2026-10-29/arithmetic-acceptance/final.json).

## Goal4: theorem scope and foundation boundary

**Goal4 is complete at separately checked foundations.** Agda proves closed
literal66/compact61 equivalence; MM0 proves the closed literal55/52 arithmetic
correspondence; Rocq interprets the explicitly transcribed arithmetic formulas
in standard natural numbers and proves their agreement with original typing.
This is not a verified MM0 parser or a Rocq import of the MM0 proof. It does
not assert unrestricted open-context completeness or construct an internal
PTS consistency inhabitant.

| Component | Actual result |
| --- | --- |
| `NativeLiteralCompleteness.literal-complete` / `compact-complete` | Original Agda six-rule closed typing implies literal66/compact61 derivability, with exact subject/classifier and no remaining finite input. |
| `literal-sound` / `compact-sound` | Actual Hilbert derivations imply the same original typing; paired truncation maps give existence equivalence. |
| `CatalogueCompact.v` | Rocq61 catalogue equivalence, original soundness and applicative extraction; no minimality claim. |
| `MM0HilbertAdequacy.source_hilbert_exact` / `MM0Compact.source_hilbert_exact` | Rocq equivalence of literal55/52 derivations with the corresponding Hilbert theory; neither statement is original-typing completeness. |
| `MM0OriginalCompleteness.mm1` | Closed original typing iff literal55/52 derivability for arbitrary numerical subject/classifier codes, via actual source compilation and bracket abstraction. |
| `MM0ArithmeticTyping.original_typing_exact` | Literal numerical original-typing trace iff native `Typing.typ` on exactly encoded contexts, subjects and classifiers. |
| `MM0ArithmeticTyping.original_typing_reconstruct` | Every accepted numerical judgment reconstructs an original native context, annotated subject, classifier and typing derivation. |

`Derives` in the Agda result is propositional truncation of finite derivation
trees. `literal-derivation` produces a tree from an explicit forward-program
judgment, while the unconditional original-typing compiler supplies such a
judgment under truncation. No arbitrary proof-to-untruncated/MM0-certificate
extractor is claimed. The Strong/finite243 source is used through the actual
forward compiler and concrete finite atom replacements; it is not simply
identified with the literal Hilbert signature.

Rocq [product generation](HilbertProductGeneration.v),
[regularity](HilbertRegularity.v) and native applicative reflection remain
independent intermediate results. The completed Agda route does not assume
the external Bunder–Dekkers completeness theorem or an unproved finite-template
inclusion. The earlier [goal4 audit](../../docs/direct-r-handoff/verification/goals45-audit-2026-10-29/goal4.txt)
records the historical gap, not the current acceptance. The former goal4
closure plan is discharged by the actual MM0 compiler and native arithmetic
bridge above.

The [goal5 pilot](../self_consistency/LOW-VALIDITY-PILOT.md) has progressed from
identity iteration through a branching resource checker to native source-indexed
Analysis/Arguments graphs. Standard realizations agree with the resource
checker; an actual full-rank13 consumer derives output Can2. Fixed erasure
constructs both graphs without analysing the discarded argument. Fixed
duplication retains two analyses of the same argument and constructs both
graphs and both validity maps, deriving actual self-comparison truth from
independent diagonal traversals. Valid stays at rank1. Structural lifting now
passes [fresh acceptance](../../docs/direct-r-handoff/verification/combinatory-goal5-lifting-2026-10-30/acceptance/final.json):
its independent driver has fibre rank14, and full-rank15 consumers construct
both endpoint analyses and both source generations. Empty-arrow comparison
wrapping has full rank9. [Fresh acceptance](../../docs/direct-r-handoff/verification/combinatory-goal5-triple-2026-10-30/recovery-2026-11-04/acceptance/final.json)
now covers the complete native three-occurrence transport: both endpoint graphs,
graph-derived canonicality
and both validity maps have full type rank15. The actual complete standard
application preserves the literal residuals and their evaluations, including
false results. Its separate registration release gate also passes. This is a
new complete audit; the recovered earlier build alone was not fresh acceptance.

Two separate external milestones now have fresh acceptance. The
[fixed-head parser and revival audit](../../docs/direct-r-handoff/verification/combinatory-goal5-substitution-2026-11-04/acceptance/final.json)
covers the total proof-spine parser, accepted-source compatibility and target
construction. Independent compatible child analyses preserve both checker
outcomes; naive rewriting can instead turn rejection into acceptance at the
same context and classifier. The
[general substitution audit](../../docs/direct-r-handoff/verification/combinatory-goal5-substitution-2026-11-04/general-acceptance/final.json)
covers occurrence-indexed replacement derivations, accepted root-beta
certificates at the same literal classifier with an explicit context
permutation, and finite weak-head paths. Root contraction and function-position
reduction are covered; enclosing binders are not. `ResourceSubstitutionBinderOrder`
proves a stronger boundary: the source `lambda z. (lambda x. x z) z` has
classifier `[ground,F] => ground`, where `F = [ground] => ground`, but no raw
target certificate has that classifier. The target is accepted at
`[F,ground] => ground`. This is not an original-PTS typing counterexample.

The total external proof-stream transformer and its root-beta wrapper now
compute the preserved certificates. `walk_subst_at` identifies the literal
output, ordered context splice, consumed occurrence slots and untouched suffix;
`accepted_contract_beta` covers every accepted raw root-redex certificate.
`ResourceSubstitutionComputedHead.run_preserves` executes supplied finite
root/function-position schedules with the same classifier and context up to
permutation. The functions do not call the checker or replace their outputs
using `infer_complete`. All four modules pass
[fresh joint acceptance](../../docs/direct-r-handoff/verification/combinatory-goal5-transform-2026-11-05/acceptance/final.json):
106 public declarations closed, 42 compiled source matches and exact pristine
assumptions. General rejected-candidate preservation,
arbitrary-binder preservation and normalization are not claimed.

The native selected-variable clause and empty/cons argument threading now pass
[fresh joint acceptance](../../docs/direct-r-handoff/verification/combinatory-goal5-native-substitution-2026-11-05/acceptance/final.json).
They retain the exact replacement proof, ordered use log and untouched suffix;
actual folds construct all indexed generations and compute output/suffix data.
Standard realization covers arbitrary occurrence-slot lists and suffixes, with
literal worker agreement and projection beta laws. Selected consumers have
full type rank11 and argument consumers rank13. Their nonempty argument visits
share the same selected-variable source; these selected-only modules do not
supply the general traversal, Analysis and low-validity consumers described
below.

The independent [iterated-lift chain](../self_consistency/ResourceAnalysisLiftChain.v)
now composes arbitrary finite sequences of zero-cutoff lifts, retaining the
certificate, resource classifier and literal residual. Its fibre is U16; the
step and actual Analysis/generation consumers have complete types in U17.
Separate base evidence constructs the final evidence, without desired-output
fields. [Standard coverage](../self_consistency/ResourceAnalysisLiftChainCoverage.v)
chooses one residual program for all counts and combines the chain with the
selected-variable operation at standard data. All eight modules pass
[fresh joint acceptance](../../docs/direct-r-handoff/verification/combinatory-goal5-lift-chain-2026-11-05/acceptance/final.json).
This is not extraction from arbitrary selected-driver inhabitants or a Valid
map.

The native unselected-variable clause now passes [fresh acceptance](../../docs/direct-r-handoff/verification/combinatory-goal5-unselected-2026-11-05/acceptance/final.json).
Its fibres have rank 12; the constructor has full type rank 12, and generation
and payload consumers have full type rank 13. They derive all eight endpoint
generations and extract actual payloads. A genuine `Lift(k,j,i)` keeps
the proof and stream unchanged, with an empty use log and unchanged suffix.
Standard realization proves exact original `push`/`subst_at` and worker
agreement, with source/target scope proved separately. No Analysis/Valid
transport or general traversal is claimed.

Native annotated source substitution now passes [fresh acceptance](../../docs/direct-r-handoff/verification/combinatory-goal5-source-substitution-2026-11-06/acceptance/final.json).
`Subst k v M M′` has a U4-valued motive and fibres U14; recursive constructors
and consumers have full types in U15. Constructors use independent input
generation and operation guards; consumers derive both endpoint generations
and compute the output by folding actual payloads. Standard witnesses identify
that computation with original `subst_at`, including product and lambda
annotations, and construct native scope at the computed result. Arbitrary-inhabitant scope and Analysis/Valid transport
are not claimed.

The [joint native Walk/Arguments construction](../../docs/direct-r-handoff/verification/combinatory-goal5-native-walk-2026-11-06/COMMANDS.md)
now supplies all seven constructors, both Analysis endpoints and a fold deriving
three Boolean guards with `Valid(needs) -> Valid(source) -> Valid(target)`.
Motive U5, fibres U18 and actual consumer types U19 leave Valid at U1.
These consumers require a joint certificate with compatible classifiers and
context operations; they do not yet construct it for arbitrary worker results.
The first of the earlier three merged stages now has a [formal re-entry blocker](../../docs/direct-r-handoff/verification/combinatory-goal5-step1-boundary-2026-11-07/BLOCKER.md).
In the open low-Bottom context, raw source Analysis and low Valid need not admit
any native target Analysis at the required classifier. Independently compatible
inputs and external accepted-input substitution are unaffected. The
[low-observation revision](../../docs/direct-r-handoff/verification/combinatory-goal5-reentry-revision-2026-11-07/REVISED-INTERFACE.md) now supplies actual Analysis lowering
and a low-Bottom abort, plus an external type-sensitive weak-head probe
criterion. Obs0 alone cannot use the rank2 validity motive or derive
target-residual Can2.

Three additions pass [fresh acceptance](../../docs/direct-r-handoff/verification/combinatory-goal5-failure-reentry-2026-11-07/acceptance/final.json):
95 public reports closed (409 total), 112 sources/113 objects, fresh build
1915.690s and complete recursive VM 2508.916s. Pristine build/kernel pass in
3.209s/6.383s with exact inventory agreement; all 2326 prior proofs are
preserved. The archive verifies 229 artifacts/133 canonical source references.
External mutual Analysis/ArgumentAnalysis now guarantees literal worker output,
exact ordered use log and untouched suffix for an exact-length replacement
prefix. Every raw analysed root redex computes `Rewritten`, including false
residuals. A completed target can nevertheless lack Analysis or revive acceptance.
Native failure retains low Bottom and a separately canonical false status while
independent data operations compute; this status is not the target residual.
The selected adapter uses genuine subject/proof/log/suffix projections and
enters the earlier mismatch from its actual source Valid. Its operational inputs
are closed, although its failure proof may live in an arbitrary open context.
External finite composition does not supply a native iterator. The
[current protocol](../../docs/direct-r-handoff/verification/combinatory-goal5-failure-reentry-2026-11-07/FAILURE-PROTOCOL.md)
leaves uniform native worker construction, compatible assembly and general
re-entry open, followed by all-six-rule soundness, probe termination and
internal separation, the exact consistency inhabitant and Hilbert/MM0 transport.
The separate [Good interface](../self_consistency/ResourceConditionalObservations.v)
has rank-3 fibres and a rank-4 `Can2` guard, with typed conditional and literal
conjunction maps. Its payload `P:U0` excludes operational `C:U3` outputs.
Its separate [fresh acceptance](../../docs/direct-r-handoff/verification/combinatory-goal5-conditional-observation-2026-11-07/acceptance/final.json)
closes all 27 public reports (42 total), with 29 sources/30 objects and exact
pristine inventory. Six-rule closure, native worker realization and re-entry
remain open. Goal5 is open.
The following exact target and historical acceptance gates remain in force.

## Goal 5: what is already achieved

| Area | Completed work | Boundary |
| --- | --- | --- |
| Combinatory finite models | Finite overflow/guarded algebras, all-valuation rule validity, least Horn closure, exact source reconstruction and empty Void for each external fragment. | A finite syntax carrier alone is not this model. Total unguarded finite applicative/native models are ruled out by separate checked results. |
| Combinatory internal soundness | Actual typed PTS reflection/refutation terms for arbitrary guarded queries and proof inhabitants, at a common rank-four interface. | Fragment bounds, domain/table construction and negative branch generation remain external. |
| Goal 3 | Cofinal finite restrictions of actual `PTSNormal`, coherent inclusions, exact finite ordinals for all four sorts, graded native application and actual typed-fibre extraction. | These enumerate canonical syntax/values, not complete independent proof histories or the draft's typed-equality certificates. Their original-PTS coverage theorem takes an external source derivation. |
| Native certificates | Independent six-rule certificates, exact soundness/completeness, faithful serialization, raw checking and source-rank compression covering all recorded fields. | Current equality certificates are untyped beta zigzags, not the draft's explicitly typed equality system `T^e`. |
| Native resources | Original-PTS raw carriers and generation guards, structurally independent resources, fixed-rank resource histories/capacity and represented comparison/lookup operations. | These do not supply a uniform semantic handler for all original rules. |
| Native fixed-bound rejection | `CheckerGuardAgreement.refuter_typed`, `refuter_type_sorted` and `arbitrary_horn_refuted` construct rank-four refuters with no supplied model/refuter, for every external bound and arbitrary guarded inputs. | The construction uses externally established rejection of each table entry; it is not one term with an internally quantified bound. |
| Semantic pilots | Exact obstructions to a literal fixed-rank reducibility interpretation; external normal-reduct transport across arbitrary conversion; native abstract transport combinators. | Concrete internal strip, annotated substitution/application and the complete semantic clause package remain open. |

These are substantial object-level results. Describing them merely as
canonical-input computations would understate them. Conversely, their common
rank bound does not turn the external family of programs into one internal
program producing the appropriate model/refuter from a represented budget.
For example, the combinatory Void-table fact is certified using external
`NativeCanonicity`; the native fixed-bound refuter inherits external
normalization/canonicity through `raw_bottom_rejected`. This is legitimate
certification of each constructed term, but it leaves the uniform step open.

Detailed source evidence is in the
[combinatory audit](../../docs/direct-r-handoff/verification/goals45-audit-2026-10-29/combinatory-goal5.txt)
and [native consistency audit](../../docs/direct-r-handoff/verification/goals45-audit-2026-10-29/self-consistency.txt).

## Preserve the exact target

The original [consistency plan](../self_consistency/README.tex) fixes

`c : J(NAT(Con^pred(T^e)))`.

Here `T^e` uses explicitly **typed** equality judgments; `Con^pred` is a
specific predicate-only arithmetic statement about its proof checker and
trace witnesses; `NAT` uses finite von Neumann ordinals. It is not a statement
about all inhabitants of a polymorphic Church numeral type. The draft fixes
`J` through `H_<omega -> R -> WF -> T`, restricted to first-order `H` for
the transfer step. A different interpretation or certificate predicate needs
an internal comparison, not just agreement on standard codes in Rocq.

Three targets must therefore stay separate:

1. The completed external family of internal fixed-fragment refuters.
2. The direct roadmap's proposed single term
   `bs : forall q b, Res(q,b) -> AccBottom(q) -> Bottom`, followed by a
   resource-admissibility formulation. Neither term is currently constructed.
3. The original fixed `J(NAT(Con^pred(T^e)))`, including predicate/interpretation
   adequacy and the final MM0-verified construction.

The second is a possible route towards the third, not its definition. Even a
completed `bs` would need resource elimination and a proved comparison to the
fixed target. Resources must describe independently generated structure and
capacity; they cannot contain rejection, successful normalization or the
sound model that the theorem is supposed to construct.

## Feasibility assessment

**The specified goal is a credible research target, but its attainability is
not yet proved. There is no established impossibility result for it here.**
The next work should test the mathematical bottleneck, not extend generic
checker/Church infrastructure that is already available.

Gödel's second incompleteness theorem does not settle this question just
from the phrase “proves its own consistency.” One must establish the
derivability/fixed-point hypotheses for this particular interpretation and
proof predicate. Nor does interpreting the weak arithmetic R prove that those
hypotheses fail. Pakhomov's paper gives an actual predicate-only finite-ordinal
self-verification example; its Appendix A shows `H_<omega` and R mutually
interpretable, and Corollary 5.3 supplies the first-order `2S` transfer used
by the draft. These are external mathematical inputs, not checked PTS proof
terms. [Primary paper](https://arxiv.org/pdf/1907.00877v2).

Two routes have different risks:

**Arithmetic transfer, recommended first.** The original draft supplies a
concrete on-paper route: elementary resource-typing separation of inert
constants; tagged product projections; a scoped, permissive graded auxiliary
calculus `G`; one-way source elaboration; polynomial-size active subject
reduction; degree passes; and grade-zero terminal impossibility. With a
supplied tower, the whole proof history has a fixed elementary bound. This
would yield EA witnessed bounded soundness, then the stated transfer and `J`.
The previous repository review found no concrete flaw in that argument; it
did not certify it. The draft's “completed” theorem labels refer to the
on-paper argument, not a formalized EA proof or a constructed PTS inhabitant.

This route deliberately preserves a weaker auxiliary judgment without
reconstructing original type formation at every intermediate step. Its rules
are analysis tools only. The later fixed-rank obstruction for a *literal
functional interpretation of original dependent products* does not refute it.
It also avoids requiring a single internal normalizer or direct higher-order
comprehension interpretation in PTS. The existing effective R interpretation
may support the final leg, but its agreement with the stipulated `J` must be
proved before substituting it.

**Direct internal bounded soundness, alternative.** The fixed-bound and
generic-consumer infrastructure is strong, but the central invariant is still
missing. Literal products raise the semantic fibre rank; ordinary double
negation does not repair that. Normality alone is not closed under
application, head observations are not conversion invariant, and untyped
conversion intermediates need not normalize. The current abstract normal-
transport interface avoids the last mistake, but does not yet prove internal
strip or source application. Stratified certificates or joint source/target
graphs remain candidates, not proved solutions. See
[SEMANTIC_PILOT.md](../self_consistency/SEMANTIC_PILOT.md).

The original target therefore seems worth pursuing through the supplied-
resource arithmetic route. It is not justified to promise that the remaining
work is routine, or to declare the entire goal impossible because the direct
functional candidate failed.

## Work plan and acceptance gates

1. **Freeze the checker and interpretation artifacts.** Specify an independent
   `T^e` certificate grammar/checker with typed equality, binary coding and
   predicate-only trace formula. Reuse the raw codecs/rank-compression ideas
   through proved maps; do not rename the existing original-typing checker
   with untyped equality certificates `T^e`.
   Give the precise finite-ordinal formula and stipulated `J`, including the
   chosen source deduction systems. Audit incompleteness hypotheses for that
   formula rather than for an unspecified “standard” consistency statement.
   A one-way checker bridge may suffice for a soundness proof; do not impose
   an unnecessary converse, or use external equivalence as internal adequacy.

2. **Run two small mathematical feasibility pilots before broad development.**
   First formalize resource-typing transport along arbitrary supplied beta
   zigzags, including inverse substitution with occurrence provenance and a
   fixed polynomial one-step size bound. Second define scoped `G` certificates
   and prove the difficult dependent beta/application transport with tagged
   projections, counting annotations and the whole returned proof tree.
   Establish the one-way source-packet lift without recursively invoking the
   desired regularity/elaboration result. Test the degree-label invariant
   against conversions and substitution. Failure here must yield a precise
   counterexample or a revised proved lemma before adding more infrastructure.

3. **Prove supplied-resource arithmetic soundness.** Assemble compression,
   elaboration, active passes and terminal exclusion. Prove a fixed polynomial
   `q` and an actual EA derivation of
   `P(p) /\ Tower(q(bitlength(p)),2,B) -> false`.
   Count the full proof/trace history, not just the reduced subject. In
   particular certify the fixed polynomial recurrence for proof transport and
   its elementary bound in supplied `B`. Then prove the eventual inequality
   `q(bitlength(p)) <= floor(p/2)` and handle the finite exceptions. Prove EA
   trace correctness `P^pred(p) -> P(p)`, including all trace witnesses and
   bounded absoluteness under the chosen cut restriction, and the comparison
   between the draft's seed-two and the published seed-zero tower domains.
   Only then conclude the exact `2S`-restricted predicate-only consistency
   sentence. A Rocq
   theorem about standard naturals alone is not an EA derivation; use an
   independent EA proof calculus/certificate or a proved proof-producing
   formalization interface. Do not assume variable-height tower totality.

4. **Materialize the transfer and final interpretation.** Produce the finite
   `H` derivation for this sentence by the Corollary 5.3 construction, and
   realize it through the fixed `J` as an original annotated PTS term. A
   general formalization of every external interpretability theorem is not
   required if the particular finite translated derivation is independently
   checked. All its axiom realizations and substitution/equality steps still
   have to be supplied. If a different R realization is substantially easier,
   prove the needed internal comparison before changing the target.

5. **Deliver the particular MM0 consistency witness.** Goal4's general
   closed correspondence is already accepted. Once the original PTS
   consistency term and typing certificate exist, construct and independently
   check the particular arithmetic/MM0 certificate for that exact witness.
   The separately checked general theorems do not themselves supply a
   cross-kernel certificate extractor or the missing consistency term.
   Report separately the PTS inhabitant, its exact consistency type, and what
   MM0 independently verifies. Refresh kernel/assumption/checker evidence and
   update the research note/PDF at this proof milestone.

The alternative direct branch should resume only at its existing M1/M2
semantic gate: a concrete fixed-rank invariant, hard application/substitution
and conversion handlers, then an internally constructed clause package and
resource coverage. Another externally generated family, generic consumer or
common rank calculation does not pass that gate. Goal 3 is now available
infrastructure; old statements that its QIIRT/fragment interfaces are still
unbuilt no longer govern this plan.

## Evidence and next task

The historical goal5 feasibility reports and comparisons are retained in
[the audit archive](../../docs/direct-r-handoff/verification/goals45-audit-2026-10-29/).
The newer goal4 acceptance records are linked above; this documentation
update does not rerun or broaden their proof scope.

The [direct pilot](../self_consistency/LOW-VALIDITY-PILOT.md) now includes
branching recognition, native source-indexed Analysis/Arguments, standard
coverage and finite erasure/duplication graph construction with low-validity
transport. Structural lifting and empty-arrow comparison wrapping are accepted.
The complete native three-occurrence frame and its actual standard applications
now pass [fresh acceptance](../../docs/direct-r-handoff/verification/combinatory-goal5-triple-2026-10-30/recovery-2026-11-04/acceptance/final.json)
and the separate registration release gate. The external computed worker,
root-beta wrapper and finite-schedule executor now pass
[fresh joint acceptance](../../docs/direct-r-handoff/verification/combinatory-goal5-transform-2026-11-05/acceptance/final.json).
The native selected/list operational gate now has separate
[fresh acceptance](../../docs/direct-r-handoff/verification/combinatory-goal5-native-substitution-2026-11-05/acceptance/final.json):
217 public declarations, all closed, and 59 compiled source matches, with exact
pristine assumptions. It constructs generation and output/suffix data, not
Analysis or Valid. The independent iterated-lift chain and its actual
base-to-final consumers now pass [fresh joint acceptance](../../docs/direct-r-handoff/verification/combinatory-goal5-lift-chain-2026-11-05/acceptance/final.json).
Joint traversal certificates now have native Analysis and forward-validity
consumers. Low observations now repair the output interface, and an external
probe theorem isolates type-sensitive separation. The accepted
failure protocol adds external raw-worker totality and reusable native failure
evidence at actual selected outputs. The separately accepted Good interface
supplies conditional low work and Boolean guards.
The next step is six-rule conditional-algebra closure, then uniform native
execution and all-clause realization, compatible assembly and native iteration.
These must preserve actual output/log/suffix computation, independent scope and occurrence/
context order. The selected adapter's closed operational inputs and external
finite failure composition do not supply that producer. Obs0 alone still lacks
target-residual Can2 and cannot use the rank2 validity motive. The ordered-binder,
revival and completed-target-without-Analysis examples remain regression cases;
operational failure and checker rejection must remain distinct. Arbitrary native
graph inversion is a stronger alternative, not a consequence of these finite
constructors.
The literal typed-equality certificate grammar and general resource-transport
gate remain explicit. Inspect the original-typing
grammar with untyped equality certificates and the draft's
`lem:ea-constant-separation` before choosing reusable
definitions. Keep the original checker and all accepted fixed-bound results
intact. The completed goal4 correspondence is available, but none of the
goal5 internal soundness or transfer obligations is discharged by it alone.
