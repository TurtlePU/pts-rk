# Combinatory formulations of PTS-rk

The [November 25 takeover guide](../../docs/direct-r-handoff/STEP2-TAKEOVER.md)
records the remaining consistency proof, its next Rocq obligation and the
commands for reproducing the checked frontier from a clean clone.

The [consistency-route and redundancy review](CONSISTENCY-ROUTES.md) records
why `TyExact` is optional, which finite-fragment components already share an
implementation, and the remaining safe consolidation points. The note now
omits TyExact and the local-finite-satisfiability detour, and presents the
canonical typed fragments before their Church realization. Useful bounded
Horn reflection remains. The review also
specifies a direct code/low-rank-validity pilot without EA or set theory.
Its [algebraic reformulation
analysis](CONSISTENCY-ROUTES.md#essentially-algebraic-and-equational-hilbert-presentations)
gives an exact finite essentially algebraic Hilbert presentation, and a
four-sort equational consistency encoding with one nondegeneracy axiom.

This development uses the original annotated `Syntax.Term nat`,
`Typing.typ`, `Ranks.RankSorts`, and beta conversion. It does not extend the
original calculus with constants or eta conversion. Combinator names denote
closed original terms.

The concise [LaTeX–Markdown note](CombinatoryPTS-rk.tex) and
[compiled PDF](CombinatoryPTS-rk.pdf) give a rank-typed SK interface, a full
dependent Hilbert catalogue, and generalized algebraic presentations. The Rocq
namespace is `PTSrk.Combinatory`. The PDF's proof badges link to adjacent Rocq
and Agda files; keep the PDF with those sources.

The introduction states the six goals of the second PTS-rk paper: three
principal Agda presentations (Church-encodable natural-model QIIRT,
binder-free normal-first model, and cumulative bounded fragments),
Hilbert/MM0 correspondence, internally sound partial finite models toward
the specified consistency target, and indexed self-interpretation with
source folds and CPS. The [second-paper plan](SECOND-PAPER-PLAN.md) gives
the staged work, acceptance criteria and encoding/uniformity contracts.
The first two principal interfaces have concrete checked realizations:
[PTSNatural](agda/PTSNatural.agda) with [original and displayed adequacy](agda/PTSNaturalAdequacy.agda),
and [PTSNormal](agda/PTSNormal.agda) with the [fixed-program obstruction](agda/PTSNormalObstruction.agda).
The natural model's Church realization uses ranked indexed certificates and
lawful typed handlers; it does not assert arbitrary native Church no-junk.
The obstruction retains the explicit external lower bound and machine
simulation. The third interface, [PTSFragments](agda/PTSFragments.agda), now
restricts the actual normal model to cofinal finite payload/telescope grades.
It has coherent inclusions, original-input coverage, exact finite ordinals
for all four sorts and [input-only application grades](agda/PTSFragmentsApplication.agda).
The [native Church application](agda/PTSFragmentsChurchApplication.agda)
computes whole canonical values; [typed fibre extraction](agda/PTSFragmentsChurchActual.agda)
returns actual original inhabitants. Bounds are irrelevant, preserving closed
whole-value computation. These fixed-grade families do not supply uniform
internal soundness or an all-grade evaluator. Current verification scope is
recorded in [EVIDENCE.md](EVIDENCE.md).

The [quantitative
construction](../../docs/direct-r-handoff/verification/combinatory-goal5-positive-joint-resources-2026-11-08/CONSTRUCTION.md)
now combines
all-stage worker accounting, the actual compressed source producer and bounded
native auxiliary construction. The [acceptance
record](../../docs/direct-r-handoff/verification/combinatory-goal5-positive-joint-resources-2026-11-08/acceptance/final.json)
and
[commands](../../docs/direct-r-handoff/verification/combinatory-goal5-positive-joint-resources-2026-11-08/COMMANDS.md)
report
573 closed public reports (1,050 total), 160 exact sources/161 objects, full
recursive VM checking and exact fresh-pristine assumption agreement, with all 2,384
prior proofs preserved. This is dependency-closure verification;
[EVIDENCE.md](EVIDENCE.md) retains the earlier audits and their exact scope.

For an accepted original closed source certificate of serialized size `N`,
the actual compressed producer's recorded resources and encoded history are
bounded by `tower(256*(N+1)^3+18, 2)`. An external memory calculus retains
arguments and annotations discarded by beta reduction. Typed degree descent,
confluence and strict beta size growth bound every original reduction chain;
that independent profile bounds the accepted positive certificates. No
output-cap premise or existing final normalization theorem supplies this bound.

Concrete requests construct native operation, checking and joint-lifting
witnesses from measured inputs and independent checking traces. For fixed
method heads, auxiliary constants and request counts per frame, their assembly adds an
explicit constant to the source tower height. The supplied-tower comparison
bounds small inputs separately. These are bounds on
recorded syntax resources and actual annotated witness terms. They do not
prove bit-runtime bounds, native all-stage method typing or internal admission;
the final arithmetic proof codec and domain still require comparison.

The [joint native history consumers](../../docs/direct-r-handoff/verification/combinatory-goal5-joint-native-safety-2026-11-12/CONSTRUCTION.md) now include
recursive application, both checking endpoints, conditional U4 preservation and
certificate generation. The [counterexample](../../docs/direct-r-handoff/verification/combinatory-goal5-joint-native-safety-2026-11-12/ADMISSION-ANALYSIS.md)
shows why source typing/classifier information is needed for admission;
normalization checks alone do not suffice. [Verification](../../docs/direct-r-handoff/verification/combinatory-goal5-joint-native-safety-2026-11-12/CHECKS.md).

The [reassessed plan](../self_consistency/README.md#current-plan) prioritizes
explicit EA bounded soundness, first-order H transfer and the specified
interpretation, retaining the native route as an alternative. This avoids its
unproved native-domain comparison; the final interpretation and transferred
deduction still need checked implementations. The
[full explicit-equality source](../../docs/direct-r-handoff/verification/combinatory-goal5-explicit-source-2026-11-13/CONSTRUCTION.md)
now has an exact [predicate-only arithmetic trace](../self_consistency/ArithmeticCheckerArithmetization.v),
standard acceptance equivalence, and an independent EA trace-correctness
deduction. The actual compiler, reconstruction and original-support compression
have proved size, rank and execution bounds in original binary length;
[resource composition](../self_consistency/ExplicitTranslationResources.v)
gives `tower(19*(L+1)^3+151,2)`. Stage 1 is complete.
[Fresh verification](../../docs/direct-r-handoff/verification/combinatory-goal5-stage1-2026-11-13/CHECKS.md).
The next stage is bounded EA soundness, beginning with the selected-variable
and lambda/application type-transport arguments.

The resource interface already retains generation and U4 validity through
fixed-answer continuations, using the existing tower graph. Exact standard
execution counts and the binary-checker constructor instance are proved.
Goal 4 remains complete; goal 5 remains open.

The [note](CombinatoryPTS-rk.tex) and [PDF](CombinatoryPTS-rk.pdf) now consolidate
the consistency discussion around these results and obligations, retaining all
prior proof links and the complete MM0 appendix. [Document verification](../../docs/direct-r-handoff/verification/combinatory-goal5-reassessment-2026-11-13/note/audit.json)
and [new resource-proof verification](../../docs/direct-r-handoff/verification/combinatory-goal5-reassessment-2026-11-13/CHECKS.md) give the current evidence;
[EVIDENCE.md](EVIDENCE.md) retains historical checkpoints.

The positive-certificate route has external source admission from every accepted
original six-rule/raw source certificate, weak-head completion and closed Bottom
rejection. It preserves original annotations and dependent substitution.
Native stage-zero histories cover all cutoffs and depths with independent
replacement traces, deriving output checking and conditional truth preservation.
Their shared guard package is U4, history fibres U18 and full consumers U19.
Earlier beta-return terms compute literal output codes and derive rank-1 truth
from independent child evidence; checking fibres are U16. No admission bridge
from rank-four generation to arbitrary checking traces is proved. The numerical
witness bounds above support the remaining native soundness construction;
they do not assert an all-stage typed native producer.

The earlier [semantic
pilot](../../docs/direct-r-handoff/verification/combinatory-goal5-coverage-2026-11-07/SEMANTIC-BLOCKER.md)
stopped the attempted low-Good/direct coded-stack interface at dependent
application; that interface remains blocked. Independently,
[typed equality certificates](../self_consistency/TypedEqualityCertificates.v)
and their [raw codec](../self_consistency/TypedEqualitySerialization.v) pass
[fresh
acceptance](../../docs/direct-r-handoff/verification/combinatory-goal5-coverage-2026-11-07/acceptance/final.json):
75 public reports closed, 20 sources/21 objects and exact pristine inventory.
They construct external one-way erasure of arbitrary accepted raw inputs to
the existing checker. [Source
review](../../docs/direct-r-handoff/verification/combinatory-goal5-coverage-2026-11-07/REVIEW.md)
keeps standard-presentation completeness and internal trace comparison open;
[commands and retained attempts](../../docs/direct-r-handoff/verification/combinatory-goal5-coverage-2026-11-07/COMMANDS.md)
record this dependency-closure audit.

[SK.v](SK.v) proves typing and forward native beta correctness of intrinsic
simply typed SK codes and deterministic bracket abstraction without eta.
The surface has only S and K; identity is derived as S K K. The note gives
a checked linear numeral family of 10n+4 atoms, with rank and arithmetic
computation theorems. Arbitrary dependent compilation is
not inferred: the full 61-shape Hilbert catalogue is a separate presentation.

[CatalogueCompact.v](CatalogueCompact.v) reduces the reference catalogue
from 65 to 61 shapes by deriving P4/P5/K12/K14. It proves equivalence with both
reference catalogues, original typing soundness and applicative extraction.
[MM0Compact.v](MM0Compact.v) proves the corresponding 52-rule MM0 view has
exactly the reference theory's Hilbert judgments. The generated view omits
three axiom rows; [actual universal MM1 proofs](CombinatoryPTS-rk-compact.mm1)
derive the removed shapes. `check-mm0.sh` checks both views with the elaborator
and independent checker. The 65-shape/55-rule sources remain reference interfaces
for the existing finite-model development; 61 is not claimed minimal.

The [goals 4–5 audit](GOALS45-AUDIT.md) records the current proof boundary.
[NativeLiteralCompleteness](agda/NativeLiteralCompleteness.agda) now proves
unconditional closed original six-rule typing implies literal66 and compact61
Hilbert derivability, with soundness in the reverse direction and the exact
annotated subject/classifier unchanged. All42 domain-prefix positions have
actual typed forward replacements. The six S5 cases use independently proved
[raw typing](agda/CombinatoryCanonicalSFifth.agda) and a
[structural support invariant](agda/CombinatoryCanonicalSupport.agda) excluding
S5 atoms before replacement; no finite table or Readout premise remains.
Derivability is propositional existence of a finite derivation, not an
untruncated extractor from arbitrary original typing. The independent MM0
correspondence and Rocq arithmetic interpretation are separate results below.
The final facade passes its bounded safe check in11.299s without warnings;
the unchanged fresh all876 Agda check passes in1977s with zero warnings and exact copied/live hashes.
[Independent audit](../../docs/direct-r-handoff/verification/combinatory-deduction-2026-10-29/alternative/LITERAL-COMPLETENESS-REVIEW.txt).

Rocq [product generation](HilbertProductGeneration.v) and
[regularity](HilbertRegularity.v) remain independently checked. Their typed
neutral contractions decrease original beta reduction; original normalization
supplies only the external well-founded measure. The forward compiler and
finite literal replacement provide the completed alternative in Agda.

The actual [MM0 metatheory](mm0/DerivationTrace.mm1) proves the closed
original/literal55 and original/literal52 equivalences in
[MM0OriginalCompleteness](mm0/MM0OriginalCompleteness.mm1):
`mm0OriginalReferenceExact` and `mm0OriginalCompactExact` retain the exact
annotated subject and classifier. Source coverage constructs separate subject
and classifier trees; whole bracket abstraction and source compilation build
actual applicative programs. A derived K13 compiler schema has a proved
literal52 expansion and adds no Hilbert axiom. Fresh slice44 checks 228 module
pairs, 2912 public theorems and 31,061 MM1 lines. Strict compilation, public
signature joining and independent mm0-c pass with zero warnings and exactly
the inherited 26 PA/classical axioms.
[Exact MM0 acceptance](../../docs/direct-r-handoff/verification/combinatory-deduction-2026-10-29/mm0/SOURCE-SLICE44.txt).

[MM0ArithmeticTyping](MM0ArithmeticTyping.v) separately identifies the literal
numerical original-typing trace with native `Typing.typ` through
`original_typing_exact`, and reconstructs arbitrary accepted contexts, subjects
and classifiers through `original_typing_reconstruct`. The eight-module Rocq
bridge retains exact scope, lifting, substitution, lookup and scoped conversion.
Fresh acceptance checks all 295 public declarations: 424 closed assumption
reports, 25 compiled sources, and a recursive kernel inventory equal to freshly
checked pristine upstream. Build/kernel/pristine build/pristine kernel take
22/12/3/6 seconds, all exit 0; source hashes match the snapshot and live files.
[Native interpretation acceptance](../../docs/direct-r-handoff/verification/combinatory-deduction-2026-10-29/arithmetic-acceptance/RESULT.txt).

Goal4 is complete at these separately checked foundations. The Rocq bridge
interprets the arithmetic formulas in standard natural numbers; it does not
verify an MM0 parser or import an MM0 proof into Rocq. Neither result constructs
an internal PTS consistency inhabitant. Goal5 has genuine internal refuters for
every external finite bound; its exact uniform consistency sentence remains
open. The [direct pilot](../self_consistency/LOW-VALIDITY-PILOT.md) now has
native source-indexed resource-analysis graphs, constructive standard coverage,
graph-derived Boolean canonicality and fixed erasure/duplication graph
construction. Independent diagonal evidence derives actual self-comparison
truth. Validity stays at rank1; duplication's graph, guard and two validity
maps have full type rank13. Structural lifting now constructs both endpoint
graphs and source generations at full type rank15, with exact standard residual
agreement; empty-arrow wrapping supplies both validity maps at full type rank9.
The complete native three-occurrence binder frame now passes
[fresh acceptance](../../docs/direct-r-handoff/verification/combinatory-goal5-triple-2026-10-30/recovery-2026-11-04/acceptance/final.json):
both endpoint graphs, graph-derived guards and both validity maps have full
type rank15. Its actual complete standard application retains the literal
residual programs and their exact evaluations, including false results.
Its separate registration release gate also passes. General external occurrence
substitution,
accepted root-beta certificates and finite weak-head paths now have
[fresh acceptance](../../docs/direct-r-handoff/verification/combinatory-goal5-substitution-2026-11-04/general-acceptance/final.json).
They preserve the classifier with context permutation; an enclosing binder can
change the ordered domain, and a checked example has no target certificate at
the source classifier. A separate compatible function-head parser preserves
both outcomes; unrestricted rejection preservation is false.

The external operation is now computed: `ResourceSubstitutionTransform` consumes
ordered proof streams without checker calls or recursion into replacement
proofs; `ResourceSubstitutionComputedBeta` proves acceptance of its actual
root-beta output. `ResourceSubstitutionComputedHead` executes supplied finite
root/function-position schedules, preserving the literal classifier and context
up to permutation. The four-module gate, including context splicing, passes
[fresh joint acceptance](../../docs/direct-r-handoff/verification/combinatory-goal5-transform-2026-11-05/acceptance/final.json):
106 public declarations closed, 42 compiled source matches and exact pristine
assumptions. It does not claim general rejection
preservation, reduction beneath binders or normalization.
The native selected-variable clause and finite lists of its visits now have
independent drivers, generated outputs and actual output/suffix folds. Their
complete consumer types have ranks11/13. Standard native applications are typed
and compute the external worker's literal result for arbitrary labelled opaque
proofs and an untouched suffix. This selected-only component does not yet
construct arbitrary-source Analysis or a forward Valid map.
All ten modules pass [fresh acceptance](../../docs/direct-r-handoff/verification/combinatory-goal5-native-substitution-2026-11-05/acceptance/final.json),
including 217 closed public reports, 59 compiled source matches and full
recursive VM replay with exact pristine assumptions.
The independent [lift chain](../self_consistency/ResourceAnalysisLiftChain.v)
now has fibre U16 and actual base-to-final Analysis/generation consumers with
full types in U17. [Standard coverage](../self_consistency/ResourceAnalysisLiftChainCoverage.v)
retains one literal residual for every count and combines with selected visits
at standard data. Its eight modules pass [fresh joint acceptance](../../docs/direct-r-handoff/verification/combinatory-goal5-lift-chain-2026-11-05/acceptance/final.json):
145 public declarations closed, 113 compiled source matches and exact fresh
pristine assumptions after full recursive VM checking.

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

The [revised interface and next obligation](../../docs/direct-r-handoff/verification/combinatory-goal5-reentry-revision-2026-11-07/REVISED-INTERFACE.md)
replace the high output requirement with U0 observations of the same raw
rules. Old Analysis lowers to Obs0; low Bottom fills an opened algebra.
However, `Valid(e) -> P` has rank2 and Obs0 alone supplies no target-residual
Can2, so this interface does not itself support repeated worker use.

Three additions pass [fresh acceptance](../../docs/direct-r-handoff/verification/combinatory-goal5-failure-reentry-2026-11-07/acceptance/final.json):
all 95 public reports are closed (409 total), with 112 sources and 113 objects
matched. Fresh build/full recursive VM take 1915.690s/2508.916s; pristine
build/kernel take 3.209s/6.383s, with exact inventory agreement. All 2326 prior
proofs are preserved; the archive verifies 229 artifacts and 133 canonical
source references. [Commands and retained attempts](../../docs/direct-r-handoff/verification/combinatory-goal5-failure-reentry-2026-11-07/COMMANDS.md).
[ResourceSubstitutionFailureCoverage](../self_consistency/ResourceSubstitutionFailureCoverage.v)
proves external mutual Analysis/ArgumentAnalysis totality for an exact-length
replacement prefix, retaining the literal output, ordered use log and untouched
suffix. Raw root Analysis gives `Rewritten` even for false residuals; its
completed target may still lack Analysis or revive acceptance.
[ResourceFailureState](../self_consistency/ResourceFailureState.v) retains low
Bottom and an independently canonical false status while separate data
operations compute. That status is not the actual target residual, and its
finite composition theorem is external, not a native iterator.
[ResourceFailureSelected](../self_consistency/ResourceFailureSelected.v) uses
genuine selected subject/proof/log/suffix projections; the earlier mismatch
enters from its actual source Valid. Its operational typing inputs are closed,
with an arbitrary open failure-proof context. Uniform native worker construction,
compatible assembly and general re-entry remain open under the
[current protocol](../../docs/direct-r-handoff/verification/combinatory-goal5-failure-reentry-2026-11-07/FAILURE-PROTOCOL.md).
ResourceHeadTermination now proves external weak-head completion for
resource-accepted probes and combines it with the type-sensitive criterion.
Original-PTS resource admission, internal soundness and the exact consistency
inhabitant remain open.
[CONSISTENCY-ROUTES.md](CONSISTENCY-ROUTES.md) records the route comparison.

The separate [ResourceConditionalObservations](../self_consistency/ResourceConditionalObservations.v)
interface has rank-3 `Good P b` fibres and a guard consumer with full type U4. Its typed
consumers derive `Holds(b) -> P` and combine observations at literal conjunction.
The low payload `P:U0` cannot contain operational `C:U3` outputs. Its separate
[fresh gate passes](../../docs/direct-r-handoff/verification/combinatory-goal5-conditional-observation-2026-11-07/acceptance/final.json):
27 public reports closed (42 total), 29 sources/30 objects, fresh build/full
recursive VM 58.450s/27.207s and pristine build/kernel 3.137s/6.358s with exact
inventory agreement. All 2329 prior proofs are preserved. Six-rule closure,
native worker realization and re-entry remain open.

The following checked components support goals 1 and 2. The complete natural
adequacy facade has a 499-module project dependency closure (54,822 physical
lines, including comments); the small public interfaces are not a claim of
minimal implementation size. The latest exact checking scope is in
[EVIDENCE.md](EVIDENCE.md).

| Component | Result |
| --- | --- |
| [Type codes](agda/CombinatoryTypeCodes.agda), [constant functions](agda/CombinatoryConstant.agda), [telescopes](agda/CombinatoryTelescope.agda) | Source quotation constructors, shared partial K application, arrow quotation, and typed elimination over arbitrary dependent telescopes. |
| [Identity catalogue](agda/NativeIdentityCatalogue.agda) | Seven finite schemes with original typing and exact exposure/classifier tables, including the family needed to break a concrete SKP quotation cycle. |
| [Strong SK equality](agda/SKStrongEquality.agda) | Independent simple-type equality, native beta soundness and compile–expand round trip, without eta. |
| [Direct machine](agda/DependentCombinatoryMachine.agda), [readback](agda/DependentCombinatoryReadback.agda), [annotations](agda/DependentCombinatoryAnnotations.agda) | Scoped dependent weak steps, twelve fixed head exposures and ten binder-free annotation programs; strong normalization and its termination measure are still missing. |
| [Canonical witnesses](agda/NormalizedCanonicalWitnesses.agda) | Deterministic reconstruction of entire native normal records, with six reflexivity tests across different proof histories; this still uses native syntax. |
| [Fixed catalogue atoms](agda/NativeCatalogueAtoms.agda), [source application](agda/CombinatoryCatalogueLogical.agda), [annotated trees](agda/AnnotatedCombinatorySource.agda), [S prefix](agda/CombinatorySBracket.agda) | Fixed source families and bounded telescope stages have original native realizations. The pure annotated compiler, exact opening and output typing for already realized enriched bodies are checked. Original six-rule quotation is exposed by [PTSNaturalAdequacy](agda/PTSNaturalAdequacy.agda). |
| [Prefix realization](agda/CombinatoryPrefixRealization.agda), [tuple inputs](agda/CombinatoryTupleInputs.agda) | Structural induction proves source correctness of every exact annotated prefix, including auxiliary stage heads, from independent typed arguments. |
| [Typed bracket compiler](agda/CombinatoryBracketCorrectness.agda), [dependent S case](agda/CombinatoryAnnotatedSubstitution.agda), [abstraction law](agda/CombinatoryAbstraction.agda) | Every realized enriched open body compiles to the exact pure program with a source inhabitant, dependent Pi type and substitution-uniform beta law. Original quotation and four-sort displayed correspondence are instantiated by [PTSNaturalAdequacy](agda/PTSNaturalAdequacy.agda). |
| [Canonical catalogue programs](agda/CombinatoryCanonicalCatalogue.agda), [proofs](agda/CombinatoryCanonicalCatalogueProofs.agda) | All seven basis families, classifiers and bounded stages have pure compiled strong images, exact native readback and forward reductions. Source typing of every generated annotation is still separate. |
| [Strong images](agda/DependentStrongImages.agda), [source equality](agda/DependentStrongEquality.agda) | Forward normal readback and exact native-beta/source-equality correspondence on already-Strong images, without eta. |
| [Hereditary operation](agda/CombinatoryHereditary.agda), [totality](agda/CombinatoryHereditaryCorrectness.agda), [outer normalization](agda/CombinatoryNormalization.agda) | Pure rank/size recursion succeeds on generated normal inputs under original typing and actual argument-rank bounds. Outer normalization adds explicit annotation coherence; forward reduction and readback equality are proved. The full canonical traversal and public whole-value interface below extend this earlier worker. |
| [Full metadata worker](agda/CombinatoryMetadataHereditary.agda), [correctness](agda/CombinatoryMetadataCorrectness.agda), [uniqueness](agda/CombinatoryMetadataUniqueness.agda) | All-rank hereditary substitution repairs every annotation and preserves canonical code with original metadata typing. Equal native normal readbacks determine the entire annotated code and inferred term/type/rank data. Source equality for the actual worker and normal operations is proved in [NormalSourceLaws](agda/CombinatoryNormalSourceLaws.agda). The full canonical outer traversal below now uses this worker. |
| [Strong source](agda/StrongCombinatory.agda), [actual compiler images](agda/CombinatoryStrongRepresentation.agda) | Literal-image congruence, fixed closed-head reconstruction and fixed-rank universe-code reflection; the typed compiler is explicitly rechecked against this signature. The [complete graph interpretation](agda/StrongContextualGraphInterpretation.agda), added finite represented-equality law, actual original quotation and ranked lawful-handler Church interface are checked. |
| [Normal algebra](agda/CombinatoryNormalAlgebra.agda), [whole certificates](agda/CombinatoryNormalCertificates.agda), [contexts](agda/CombinatoryNormalContexts.agda) | Pure code selects dependent application and instantiation; deterministic reconstruction removes proof histories from full Type/Term/context records. The shared evidence backend supports the public checked interface below; full outer construction and general substitution laws are now proved there. |
| [Checked carriers](agda/CombinatoryCheckedNormal.agda), [operations](agda/CombinatoryCheckedOperations.agda), [checks](agda/CheckedNormalExamples.agda) | Pure telescope/code with irrelevant deterministic-check success; relevant original typing is recovered. Open proof histories and closed whole-record beta comparisons are reflexivity. |
| [Substitutions](agda/CombinatoryCheckedSubstitutions.agda), [composition](agda/CombinatoryCheckedComposition.agda), [laws](agda/CombinatoryCheckedActionLaws.agda), [variables](agda/CombinatoryCheckedVariables.agda) | Direct hereditary substitution/composition with source-telescope budgets; category and dependent action laws, context pairing beta/eta, and exact canonical variable classifiers. Closed substitution creating a beta redex computes by reflexivity. |
| [All canonical atoms](agda/CombinatoryNormalAllAtoms.agda), [direct traversal](agda/CombinatoryNormalTraversal.agda), [public evaluator](agda/CombinatoryCheckedTraversal.agda) | All-index catalogue reconstruction and direct recursion on all four annotated application children; pure inferred data with original typing, forward/source equality and beta completeness. Whole-value proof-history equality is refl. |
| [Original quotation](agda/CombinatoryNativeQuotation.agda), [contexts](agda/CombinatoryNativeContextQuotation.agda), [public adequacy](agda/CombinatoryCheckedNativeQuotation.agda) | Every original annotated term and well-formed context maps to canonical values; original beta iff equality of whole inferred values. This is an adequacy map, separate from the direct evaluator. |
| [Ranked equality](agda/NativeLeibniz.agda), [predicative symmetry](agda/NativeLeibnizSymmetry.agda) | Original typed Leibniz reflexivity, transport and transitivity, higher-predicate-rank symmetry and actual reflexivity beta reductions. The [ranked lawful-handler interface](agda/NativeChurchDelayedInterface.agda) uses these native equality operations. |

[PTSNormal](agda/PTSNormal.agda), [its laws](agda/PTSNormalLaws.agda) and
[adequacy interface](agda/PTSNormalAdequacy.agda) collect the direct normal
algebra, computed typing, dependent beta/substitution laws and original
quotation. [Whole-value examples](agda/PTSNormalExamples.agda) include different
typing histories and a two-binder polymorphic identity whose whole value and
decoded type compute by `refl`. The carriers now use [independently generated
normal deductions](agda/CombinatoryNormalDeduction.agda), with separately proved
original soundness and completeness; [their equivalence](agda/CombinatoryGeneratedEquivalence.agda)
with the checked carriers preserves all data. [Dependent elimination](agda/CombinatoryGeneratedElimination.agda)
has explicit proof-history coherence and constructor computation/uniqueness.
On the strong source,
[total representation](agda/CombinatoryRepresentationGraph.agda) now supplies
[quotient abstraction](agda/CombinatoryQuotientAbstraction.agda) and
[type codes](agda/CombinatoryQuotientTypeCodes.agda), including substitution
naturality. The complete native graph interpretation, original quotation,
four-sort displayed equality/coverage and scoped finite243 certificate
correspondence are concretely instantiated. Native certificate constructors
and folds accept arbitrary typed fields/proofs; the [respectful target interface](agda/NativeChurchRespectfulElimination.agda)
requires a typed motive, all methods and its equation beta specification.
No arbitrary native proof-to-external-derivation extraction, Church-function
equality or automatic history independence of every fold is claimed.

The [original-syntax graph](agda/CombinatoryOriginalGraph.agda) interprets
annotated products, lambdas and applications through the [derived source
lambda algebra](agda/CombinatoryLambdaModel.agda). It preserves simultaneous
substitution and guarded beta reduction. The [actual original comparison](agda/CombinatoryOriginalOperationComparison.agda)
now derives six-rule typing quotation and conversion coherence from the
concrete native Readout/Operations.

The [proof-free Church encoder](agda/CombinatoryChurchSurface.agda) does not
normalize its input. Its [concrete unary prefix serializer](agda/CombinatoryCodeSerialization.agda)
counts all metadata and numerical fields. The [checked output bound](agda/CombinatoryChurchPayload.agda)
is `(72+40N)*5^(4+5*8^(N+1))`, where `N` counts original annotated Church input
nodes. [PTSNormalObstruction](agda/PTSNormalObstruction.agda) now adds actual
raw typing/coherence, encoder/evaluation/observation work and the derived
whole-program redex budget. The explicit external language lower bound and
machine simulation remain parameters; neither is a formalized hardness or
machine-level TOWER-completeness theorem.

The independent [SK QIIRT](agda/Combinatory.agda) defines `Con`, `Sub`, `Ty`, `Tm`
and computed `tyOf`/`RankedTy`, with dependent S/K/P families and guarded
equations. [SCanonical.agda](agda/SCanonical.agda) constructs all seven
dependent S annotation guards for every numerical instance;
[SGuardIrrelevance.agda](agda/SGuardIrrelevance.agda) proves certificate
independence. [CombinatoryApplication.agda](agda/CombinatoryApplication.agda)
constructs the canonical substituted application certificate and derives its
output-type guard, application naturality and term/type identity/composition
laws from the existing equations. No caller-supplied naturality guard remains
for this canonical reindexing. K/P/S beta guards are also derived below;
arbitrary source-certificate uniqueness remains a separate obligation.
The note's highlighted excerpts come directly from the checked sources.
Safe checking of this signature is not a native interpretation,
equality-reflection theorem or dependent-completeness proof. The
[exact expansion quotient](agda/Exact.agda)
is separately parameterized by original syntax, typing and equality data.

The independent binder-free experiment has a total SK normalizer in
[BinderFreeCore.agda](agda/BinderFreeCore.agda), with intrinsic simple typing,
forward reduction certificates and irreducible outputs. It uses neither
lambda expansion nor fuel. [BinderFreeBidirectional.agda](agda/BinderFreeBidirectional.agda)
decides an independent declarative typing relation and composes checking
with normalization. [BinderFreeCoherence.agda](agda/BinderFreeCoherence.agda)
proves weak conversion iff equality of normal forms;
[BinderFreeEquality.agda](agda/BinderFreeEquality.agda) decides that equality,
retaining every atom's type parameters. [BinderFreeQuotient.agda](agda/BinderFreeQuotient.agda)
identifies the actual weak-conversion set quotient with normal forms and
reuses the same normalizing application. Primitive identity is unnecessary;
the normal family has only S/K spines and inert ground labels. These six
modules total 1,021 lines, including proofs, comments and executable tests.

[SKNativeCanonical.agda](agda/SKNativeCanonical.agda) supplies the native-beta
reference and its actual quotient. The canonical SK pipeline
returns binder-free representatives of that stronger equality.
[SKSource.agda](agda/SKSource.agda) gives intrinsically typed lambda syntax
whose erasure preserves original typing and commutes with native greedy
passes. [SKSourceEquality.agda](agda/SKSourceEquality.agda) proves erasure
injective, recovering hidden application types from the retained annotations.
[SKSourceRank.agda](agda/SKSourceRank.agda) computes a sufficient redex-rank
budget directly from source syntax, without evaluating typing proofs;
normal sources have budget zero. [SKSourceNormal.agda](agda/SKSourceNormal.agda)
uses this budget to normalize without a partial parser or termination premise,
and proves agreement with every independently sufficient native budget.
[SKBracket.agda](agda/SKBracket.agda) compiles it deterministically to SK,
with forward native beta correctness and no eta optimization.

[SKCanonical.agda](agda/SKCanonical.agda) composes expansion, source
normalization and compilation. Its `normalize` preserves native beta meaning
and is idempotent. For inputs of the same simple type, it gives equal SK trees
exactly when the original expansions are beta-convertible.
`normal-form` returns an actual `SK.Nf`, and
[SKCanonicalNormal.agda](agda/SKCanonicalNormal.agda) proves the output
irreducible. The fixed-point family `Canonical` is isomorphic to the native-beta
quotient, has decidable equality, and supports total `apply-and-normalize`
agreeing with quotient application. `check-canonical` combines the independent
declarative SK checker with this canonical output. The algorithm uses typed
lambda syntax internally: it is not a directly binder-free canonical evaluator.
[SKCanonicalExamples.agda](agda/SKCanonicalExamples.agda) checks computation
by `refl`, including reduction under lambdas, newly created redexes, identity
codes and canonical application; function eta remains distinct.

[CanonicalAlgebra.agda](agda/CanonicalAlgebra.agda) packages these canonical
codes with computed `tyOf`, typed fibres, a proved fibre isomorphism,
normalizing application and decidable equality. It uses ordinary Sigma types,
not a claimed dependent IIRT or an assumed normalization theorem.

[NormalizedSubstitution.agda](agda/NormalizedSubstitution.agda) constructs
normal substitutions over original dependent contexts. Images have original
typing with propositionally truncated witnesses. Normalizing composition
preserves dependent typing and gives actual identity/associativity paths;
equality corresponds exactly to native beta conversion.
[NormalizedFamilies.agda](agda/NormalizedFamilies.agda) supplies normal
dependent types and inhabitants, normalized substitution action and its
identity/composition laws. Smart reindexing retains literal normal codes
and agrees with ordinary dependent transport.
[NormalizedComprehension.agda](agda/NormalizedComprehension.agda) adds context
projection, variables, dependent pairing and lifting, with proved uniqueness,
naturality and comprehension equations. Its context eta law is not function eta.
[NormalizedProducts.agda](agda/NormalizedProducts.agda) supplies universe
decoding, dependent products/abstraction and total normalized application,
with original beta and typed substitution-naturality laws. These are proved
equalities of normal representatives, not added quotient constructors.
[NormalizedExamples.agda](agda/NormalizedExamples.agda) checks polymorphic
identity/application, substitution that creates a redex in a dependent type,
typed pairing/lifting and the IR context interface.

[NormalizedInference.agda](agda/NormalizedInference.agda) computes normal types
and their universe ranks from mere original typability. The result is
independent of typing and well-formedness witnesses; computed-type fibres
are isomorphic to original typed-normal fibres. Every original derivation
normalizes into this carrier with exact native beta correspondence.
[NormalizedContexts.agda](agda/NormalizedContexts.agda) defines a genuine
inductive-recursive `Con`, `length` and decoded `context`, extending by normal
dependent declarations. Its operations derive mere well-formedness and
eliminate it using proved witness independence; no chosen certificate is
required for normalizing type/term action or computed types.
[NormalizedContextAdequacy.agda](agda/NormalizedContextAdequacy.agda) proves
decoding injective, derives context sethood and decidable equality, and gives
an isomorphism with normal well-formed native contexts. It normalizes every
well-formed native telescope, preserving and reflecting original `Typ` with
the subject and type unchanged. Normal typed fibres are isomorphic across
this context change; a dependent telescope regression computes by `refl`.

[NativeCombinators.agda](agda/NativeCombinators.agda) constructs the exact
annotated native S/K/P templates at every rank instance, with original typing,
exact sorting ranks, normal terms/types, and saturated forward beta laws.
All seven S telescope guards have native typing derivations. The atoms and
types enter the normal algebra directly and are unchanged by substitution.
These realizations alone do not constitute a recursor. The complete Strong
interpretation now uses them to cover every source point and path constructor.

[NormalizedNaturalModel.agda](agda/NormalizedNaturalModel.agda) packages the
normal carriers in the QIIRT's substitution direction, with computed
`RankedTy` and a fibre isomorphism remembering both rank and type. It derives
well-formedness internally by the original decision procedure, preserves
computed types under substitution, and supplies type/term action laws,
universe decoding and typed dependent normalizing application. Category
associativity is available in the underlying substitution library. This is
an assembled semantic interface, not the literal QIIRT recursor or a direct
binder-free evaluator; closed code-projection tests do not establish
judgmental equality of entire proof-bearing records.

[NormalizedModelComprehension.agda](agda/NormalizedModelComprehension.agda)
supplies projection, guarded pairing, last-variable typing and the
comprehension beta/eta/uniqueness laws in this interface.
[NormalizedModelAtoms.agda](agda/NormalizedModelAtoms.agda) embeds the exact
native S/K/P values at their declared ranks, with definitionally unchanged
stored subjects and proved substitution naturality for atoms and types.
[NormalizedModelAtomTypes.agda](agda/NormalizedModelAtomTypes.agda) identifies
the literal K/P classifier expressions with those native types, including
literal `fstS id` weakening, and inhabits the corresponding exact fibres.
This earlier adapter omits S; the principal route uses the checked
`NativeSClassifier` comparison and the complete Strong interpretation below.
[NormalizedModelCoherence.agda](agda/NormalizedModelCoherence.agda) proves
dependent-product injectivity including hidden component ranks, and proves
semantic `Ap` is a proposition. Thus arbitrary valid application certificates
give equal outputs and computed result types, with original typing and beta
soundness. This does not prove abstract QIIRT injectivity.

[NormalizedModelLogical.agda](agda/NormalizedModelLogical.agda) proves
universe, decoding, dependent-product and application naturality. Decoding
allows arbitrary valid guards; application allows arbitrary valid target
certificates and preserves computed rank and type.
[NormalizedModelLifting.agda](agda/NormalizedModelLifting.agda) identifies
native lift with pairing of projection-composition and the last variable,
for any valid typing guard, and gives product naturality with that pairing.
[NormalizedModelLiteralLifting.agda](agda/NormalizedModelLiteralLifting.agda)
checks composition with literal `fstS id` versus projection, including the
extension by the substituted family. It also proves arbitrary-guard pairing
congruence, guard transport and product-reindexing congruence.
[NormalizedModelLiftLaw.agda](agda/NormalizedModelLiftLaw.agda) closes the
literal specialization: native lift equals the pair built from composition
with `fstS id` and the last variable, and product substitution uses that
same pair. Both laws allow arbitrary valid typing guards.

[NormalizedModelApplication.agda](agda/NormalizedModelApplication.agda)
identifies the normalized dependent application type with substitution by
the literal identity/argument pair. The equality permits any valid primitive
argument guard. Thus `app-guarded` has the exact QIIRT point signature and a
proved computed-type equation, without assuming the desired result type.

[NormalizedModelBeta.agda](agda/NormalizedModelBeta.agda) derives semantic
application certificates from original typing of normal applications and
folds typed application trees through `runAp`. Original typing is preserved;
outputs are independent of witnesses and respect beta equality. K/S equations
hold for arbitrary valid semantic application chains without result guards.
P application and its decoded product equation require only a normal domain
and typed universe-valued family; the family is normalized after opening.
Trees have semantic leaves, so this evaluator is not the literal QIIRT
interpretation.

[NormalizedModelProduct.agda](agda/NormalizedModelProduct.agda) proves the
first-result classifier for literal weakened P and recovers the family
argument's type from arbitrary valid two-step application certificates.
Literal `fstS id` weakening has exactly the shifted native subject code.
[NormalizedModelProductLaw.agda](agda/NormalizedModelProductLaw.agda) derives
the opened-family application certificate and universe-result guards, then
proves the literal decoded `ElApp`/`Pi` beta-P equation. The equation permits
arbitrary valid application certificates and guards; neither its target
equality nor the existence of its result guards is assumed.

[CombinatoryTransport.agda](agda/CombinatoryTransport.agda) supplies
congruence along explicit dependent annotation paths, universe-result
naturality and reindexing of finite application spines with all intermediate
guards derived. It does not assume arbitrary source-certificate uniqueness.

[CombinatoryLogical.agda](agda/CombinatoryLogical.agda) constructs canonical
K/P application certificates and beta endpoint guards from ordinary typed
inputs in arbitrary contexts. `applyK-beta` is equality of typed fibres;
`applyP-beta` identifies the decoded product code.
[CombinatorySLogical.agda](agda/CombinatorySLogical.agda) derives the dependent
S codomain square, its saturated six-argument spine and beta equality in the
full typed fibre. Arguments are an intrinsically typed substitution into
the universal A/B/C/f/g/x telescope, not a desired-result guard.
These logical lemmas alone do not supply a recursor. The complete Strong
recursor is now checked in `StrongContextualGraphInterpretation`; the older
weak signature remains a separate reference interface.
The generic recursor of the cited CPP paper (Section 3.7) uses a termination
override; this repository requires a termination-checked implementation.

[IdentitySubstitutionInterpretation.agda](agda/IdentitySubstitutionInterpretation.agda)
proves a total, functional displayed interpretation of a minimal
universe/decoding signature with identity-substitution point constructors.
Structural recursion builds graph witnesses; computed-type compatibility is
extracted afterwards, avoiding a recursive call on a synthesized type.
All target operations are instantiated by the native normal model in any
normal context. General substitutions, context constructors, products,
application and quotient paths are not part of this minimal source.

[IdentityQuotientInterpretation.agda](agda/IdentityQuotientInterpretation.agda)
adds genuine type/term identity paths and set truncation. Its proposition-valued
type graphs have structurally constructed, contractible total fibres. The
interpreter erases identity actions and proves their agreement with actual
native identity substitution, including path coherence, computed-type and
decoding preservation. A source-identity-guarded decoding test computes by
`refl`.
[UniverseQuotientInterpretation.agda](agda/UniverseQuotientInterpretation.agda)
extends the minimal quotient signature with the genuine decoding--universe
path `El-univ`. Its proposition-valued graphs again have structurally proved
totality, functionality and contractible fibres. The native interpretation
preserves computed types and realizes the source path by the semantic
decoding law; `El-univ-coherence` computes by `refl`.

[DisplayedImages.agda](agda/DisplayedImages.agda) implements truncated
relational images, their identity/composition laws and preservation of
totality, functionality and contractible total fibres.
[ContextualGraphInterpretation.agda](agda/ContextualGraphInterpretation.agda)
is the public native interface to a single independent contextual source.
Its [generic fold](agda/NominalContextualApplication.agda) interprets generated
contexts, substitutions, pairing/projections, universes/decoding, products,
literal product substitution and guarded application. Each term computes a
classifier graph, with separately derived source coherence and native membership.
Graph totality/functionality and complete ranked-type preservation are proved;
no recursive call interprets a synthesized source classifier.

The source includes category and comprehension laws, both projection beta
laws, type/term identity and composition, universe substitution/decoding,
decoding substitution, Pi-sub and set truncation. Unguarded action equations
retain their exact classifier paths. The original native operations instantiate
the ordinary [model signature](agda/GenericNaturalModel.agda) and
[application interface](agda/NativeNominalApplication.agda). Proof adapters
keep native inference out of quotient-boundary checking; they add no source law.
The native recCon/recTy/recTm/recSub/recRanked and preservation declarations
retain their names. Target-parametric helpers now live under
`NominalContextualApplication.ModelInterpret(model)` and its
`Graph(composition).WithApplication(application)`.

[ContextualGraphExamples.agda](agda/ContextualGraphExamples.agda) preserves
all earlier point/path regressions and adds both nonidentity Pi-sub endpoints.
[NativeApplicationExamples.agda](agda/NativeApplicationExamples.agda) checks
open application and its original computed classifier by reflexivity.
This earlier fragment omits application naturality, fixed atoms and their
logical equations. The complete Strong interpreter now covers these cases;
the fragment remains a smaller independent regression target.

[NormalizedModelClassifierCodes.agda](agda/NormalizedModelClassifierCodes.agda)
proves the initial code laws.
[NativeSClassifier.agda](agda/NativeSClassifier.agda) now constructs all seven
actual native guards and proves whole-type equality with original SType for
arbitrary valid guards. General action/image laws avoid specializing the
native normalizer during elaboration.
[NormalizedModelNormalApplication.agda](agda/NormalizedModelNormalApplication.agda)
constructs already-normal applications and proves agreement of values,
classifiers and decoding with native normalized application. This component
alone is not source adequacy; the complete Strong paths and the actual
original/displayed correspondence are now exposed by `PTSNaturalAdequacy`.

[NativeBidirectional.agda](agda/NativeBidirectional.agda) goes beyond certified
normal inputs: structural inference and checking decide the ORIGINAL `Typ`
judgment for arbitrary annotated subjects and candidate types in a well-formed
context. An untrusted-context entry point decides `WellFormed Γ × Typ Γ t A`.
Normalization is invoked only after constructing native typing evidence;
negative branches refute all original derivations. Nine `refl` regressions
cover dependency, invalid inputs and reducible target/function types. No
separate checking judgment replaces the original rules.

This normal-form-first dependent interface retains original binders and uses
the established native normalizer. Its IR context grammar is not a simultaneous
IIRT of all normal syntax and hereditary evaluation. The later `PTSNatural`
and `PTSNormal` developments supply the complete Strong interpretation and
dependent combinatory compilation/evaluation. Full-presentation code savings
remain unproved; the earlier native-normalizer interface is retained separately.

[SKDirectSoundness.agda](agda/SKDirectSoundness.agda) proves that direct weak
SK reduction expands to forward original beta reduction at every simple type.
Direct normalization and application preserve native typing and can precede
canonicalization without changing its result. At **ground output type**,
[SKDirectGround.agda](agda/SKDirectGround.agda) proves that direct evaluation
already produces the exact native-beta canonical code: normalization,
application and conversion decision need no lambda intermediate.
[SKDirectBoundary.agda](agda/SKDirectBoundary.agda) gives canonical function
and argument inputs whose weak application has four atoms, while its canonical
function-valued result has eight. Thus weak application need not preserve the
canonical family at function output types; this does not rule out a stronger
direct evaluator.

[SKBracketSize.agda](agda/SKBracketSize.agda) proves that compilation uses at
most `4^s` atoms for a source of s nodes. The complete canonicalizer therefore
uses at most `4^(tower d N)` output atoms, where N counts the annotated native
expansion and d is the computed source budget. Each S, K or ground label counts
as one atom. This bound excludes type-index payloads, label bit lengths, proof
objects, compiler working storage and runtime.

These SK constructions are **not a replacement for the dependent PTS QIIRT/IIR**.
[BinderFreeBoundary.agda](agda/BinderFreeBoundary.agda) checks that distinct
weak-normal SK codes can have beta-equal original annotated expansions.
Function eta is not a valid repair. Both SK pipelines use simple types and
natural-number labels, interpreted as universe terms by native expansion;
unbounded labels make fixed-length fibres infinite. The canonical construction
does not supply dependent PTS coverage or strong normalization of every
combinator reduction sequence. The later `PTSNormal` supplies dependent
canonical evaluation, and `PTSNaturalAdequacy` supplies the Strong
correspondence. These are separate developments; neither establishes
full-presentation code savings or unrestricted reduction normalization here.

The Rocq quantitative proofs bound **every single-beta intermediate** of a
deterministic strategy while preserving original typing and global
redex-rank bound d.
Writing N for the annotated input's node count, the note uses Knuth's bound
`max(2,N) ↑↑ (d+1)`; [KnuthBounds.v](KnuthBounds.v) checks its comparison
with the executable binary-tower bound. Here d bounds all redex heads, not
just the outer type rank. Rank/length alone does not imply finiteness: all U_i
are distinct rank-zero, one-node normal terms. Fixing the input's finite
universe-label alphabet gives a syntax carrier of capacity at most
`(4*N+4) ↑↑ (d+3)`. For application of normal typed inputs, d is the function's
type rank. These bounds concern annotated syntax states; the separate SK
atom-count bound above does not bound a whole dependent typechecker's memory.

The checked Agda presentation gives genuine inductive-inductive-recursive
normal syntax, retaining annotations and de Bruijn scope. Its exact-length
typed fibres use the original six PTS rules, not a replacement checker.
Fix an alphabet `labels : Fin a → Nat` with `a ≤ N`; N counts every node of
the annotated term, including its type annotations. `AtMost A k` supplies an
actual injective map `A → Fin k`. The closed normal and typed-normal families
of length N inject into `Fin ((4*N+4) ↑↑ (d+3))`; typing and rank certificates
are propositional fibres, so different proof derivations are not counted as
different terms. The alphabet restriction is essential.

For application, `N = 1 + nodes f + nodes y`. The Agda raw proofs establish
the size bound for d greedy passes and **every single-beta state** of their
deterministic reduction path, without assuming typing or normalization.
`FiniteTrace` compiles that path into a walk whose states are actual finite
indices; its state type has the same Knuth bound. This does not bound the
whole walk type, proof objects or every Agda runtime allocation.

`applyTypedWithin` accepts normal IIR terms with original certificates for
`f : (x : X) → Y(x)`, `y : X`, and the function type's rank d. It returns
`TypedResult inputs`: an actual bounded normal form, a bounded forward-beta
trace, and original typing at exactly `Y[y]`. There is no optional result or
normalization premise. Original typed substitution, confluence, inversion,
subject reduction, rank uniqueness/safety and strict greedy descent are
proved in the `Native*` Agda modules. The raw untyped `applyWithinFinite`
remains a bounded attempt; it is distinct from this total typed interface.

[NativeNormalization.agda](agda/NativeNormalization.agda) also normalizes any
original typed term with a supplied semantic redex-rank bound, retaining its
exact type, rank bound, elementary size bound and bounded beta trace. It
proves conversion iff equality of normal outputs, budget independence and
idempotence. Every reachable state retains original typing and rank.
[NativeRankCoverage.agda](agda/NativeRankCoverage.agda) computes a sufficient
bound from every original typing derivation in a well-formed context, so
`normalize-typed` needs no externally supplied rank or termination witness.

[FragmentEmbeddings.agda](agda/FragmentEmbeddings.agda) gives finite typed
normal carriers per fixed type, with injective size embeddings satisfying
identity/composition and respecting conversion. [FragmentApplication.agda](agda/FragmentApplication.agda)
proves dependent application into the enlarged grade `tower d (1+s+t)`,
native equality for convertible inputs, and coherence under input embeddings.
[FragmentMachineSoundness.agda](agda/FragmentMachineSoundness.agda) certifies
the existing finite-state normalizer/application executor at the exact native
type. The finite alphabet and numerical budget premises exclude clipping;
they do not assume normalization.

[FragmentModelSoundness.agda](agda/FragmentModelSoundness.agda) interprets
independently checked certificates for **all six original rules**, under
arbitrary well-typed syntactic substitutions. Context and valuation checking
derive their native well-formedness/typing; these judgments are absent from
the raw input and its recursive acceptance predicate. The interpretation
computes a sufficient rank and finite alphabet, normalizes subject and type,
and retains exact substituted source typing. `check-and-interpret` rejects
only invalid certificates, never a normalization failure. Every native
derivation has a certificate. Normal outputs respect conversion and
substitution composition, independently of proof witnesses and budgets.

[FragmentPackages.agda](agda/FragmentPackages.agda) counts contexts, types,
values and substitutions jointly, with actual injections into finite sets
at each fixed grade. Every typed valuation has a package at computed bounds.
Alphabet inclusions are coherent and injective; finite prefix alphabets
cover arbitrary native inputs. Their size can exceed node count, so the
general normalization seed includes the alphabet size. These package bounds
do not bound arbitrary proof trees or host runtime allocations.

[NativeCanonicity.agda](agda/NativeCanonicity.agda) proves external exclusion
of `Void = Π X : U₀. X`, hence rejection of accepted closed Void certificates
and emptiness of the finite Void fibres. This is an Agda metatheorem, not an
internal PTS consistency proof. The interpretation is graded and syntactic:
it is **not itself a fixed finite first-order model**. Increasing grades
does not supply closure under every valuation. The separate guarded Rocq
models below supply fixed finite domains and total operations for explicitly
bounded quantified rules, not for the full unrestricted native interface.

For each fixed nonempty alphabet and budgets, [FiniteMachine.agda](agda/FiniteMachine.agda)
defines total finite-indexed pass/application tables and proves that their
iteration decodes to the original raw reducer whenever the source size fits
the tower budget. Overflow fallback is never used on those bounded runs.
[ChurchFinite.agda](agda/ChurchFinite.agda) generates literal original PTS
syntax for the tables and their compositions, including apply-then-reduce.
Finite Church data have rank r+1 and maps rank r+2, independently of arity:
the map reindexes continuations at the same answer type. At r=0 these are
ranks 1 and 2; generated program/type size grows with the source budgets.
This is an explicit finite-table specialization, not a general Agda compiler.

[ChurchFinite.v](ChurchFinite.v) proves original typing, ranks and forward
beta computation of every selector, unary table and finite iteration.
Agda separately checks selector typing/normality and exact size 2K+3.
Binary table generation has executable regressions; its generic native
typing/beta theorem and the Agda–Rocq compiler correspondence remain open.
Code-to-code normalization does not construct an internal semantic inhabitant
of Y[y] or bound the generated program by the source N. The external Agda
typed-totality theorem above is separate from compiler correctness.
The note describes fixed finite fragment models and Pakhomov-style internal
consistency as a programme. The checked contextual certificate interpretation
is external; its internal translation and reflection theorem remain open.
Canonical code equations are not internal finite induction.

The grounded target now includes **Void denials**, not just positive Horn
clauses: every alleged closed judgment `t : Void` implies falsity. Every
constrained model therefore has an empty ground Void fibre. The existence
condition is discharged for the actual 65-shape Hilbert catalogue using
original native normalization/canonicity; it is not a consistency assumption.
[HilbertGrounding.v](HilbertGrounding.v) proves exact grounding and ground
entailment reflection. Its substitution/reduction side conditions retain
their native meaning; the literal MM0 graph correspondence is proved below.

[FiniteHorn.v](FiniteHorn.v) computes the least model of a finite clause list
in at most its number of clauses, exactly reflecting every fragment query.
[HilbertFiniteModels.v](HilbertFiniteModels.v) instantiates this algorithm
with original judgment atoms, derives native typing, and excludes **every**
closed Void subject, including those absent from the input. Singleton-domain
models still distinguish their nullary predicates; they are not all-true
models. A signed completion additionally reflects every propositional formula
over a chosen finite observation set. Its negative facts are new constraints
relative to that fragment and need not survive addition of more source rules.

[FiniteHornChurch.v](FiniteHornChurch.v) generates literal original-PTS
query/formula/denial truth-table programs, with typing and exact forward-beta
true/false correspondence. Nonempty-input operator types have rank r+2.
Saturation/table generation is external: this is not internal uniform
reflection or a proof about all inhabitants of a Church encoding.

[FiniteUniversalHorn.v](FiniteUniversalHorn.v) goes beyond source-ground
instances: for a supplied finite candidate domain and semantic rule templates,
it enumerates **every semantic valuation**, proves exact universal-rule
satisfaction correspondence, and decides whether a relational interpretation
satisfying the denials exists.
[MM0FiniteSignature.v](MM0FiniteSignature.v) and
[MM0FiniteAxioms.v](MM0FiniteAxioms.v) supply the actual nine-constructor,
eleven-predicate signature and all 55 literal universally quantified axioms.
Every rule passes a proved sort/arity checker. A separate textual crosscheck
compares the expanded MM0 source; it is not a kernel-verified parser.
[MM0SyntaxSoundness.v](MM0SyntaxSoundness.v) proves substitution/evaluation
agreement and soundness of independent source derivations, and computes
their translation into finite semantic Horn proof trees.

[MM0FiniteSearch.v](MM0FiniteSearch.v) enumerates **all** total constructor
interpretations, rather than requiring an accepted candidate as input.
On three separate copies of an m-element domain there are
`m^(2 + 3*m + 3*m^2 + m^3)` tables. Success constructs an all-valuations
model of exactly the selected axioms plus universal Void denial; failure
excludes every interpretation at that cardinality. The current specialization
uses equal cardinalities for the three sorts. Completeness of search is not
an unconditional existence theorem or an efficiency claim.

[MM0ProjectionModel.v](MM0ProjectionModel.v) supplies a concrete two-element
model of the subtheory omitting `sveq` and `f0`, with nonempty typing and
enabled application. These omissions are essential, not minor exceptions:
substitution becomes identity and empty `form`/`ax` disable the catalogue.
Both missing axioms are explicitly refuted in this model. Full55 singleton
rejection is checked; no full55 finite model is asserted. Existence of a
successful two-element search is proved analytically, without running the
`2^28`-candidate search.

[FiniteModelRealization.v](FiniteModelRealization.v) generates actual native
PTS proofs of every finite semantic clause and a continuation conjunction of
all valuation instances, of rank at most four. Inhabitability of that
independently defined type exactly matches candidate acceptance.
[FiniteModelSoundness.v](FiniteModelSoundness.v) recursively compiles arbitrary
finite Horn proof trees to original PTS proofs; its source trees contain
no native typing premise. These are externally indexed proof-producing
translations, not one internal uniform reflection theorem over all represented
fragments or arbitrary Church inhabitants. The grounded target still uses an
infinite recursive vocabulary; none of this identifies original syntax with
a finite equational algebra.
[MM0InternalSoundness.v](MM0InternalSoundness.v) composes these results for
the literal schemas. Successful constructor search supplies a native
satisfaction certificate. The explicit projection model has an unconditional
rank-at-most-four certificate and source deduction translation; acceptance
is proved from its model, not retained as a premise.

[FiniteModelBoundary.v](FiniteModelBoundary.v) proves that total **untyped**
application with the universal K equation forces every finite carrier to be
a singleton. This does not rule out typed/guarded or directed-reduction models.
[FiniteNativeModelBoundary.v](FiniteNativeModelBoundary.v) proves a stronger,
separate obstruction even for directed reduction: native typing/beta
soundness, total compositional application, semantic conversion/type reduction
and empty Void force all Church selectors of every arity to be distinct.
No single ungraded finite term domain meets that full interface. The finite
test version gives an explicit lower bound for fragments containing k selector
tests. It does not exclude size-guarded or graded models. Applying this
obstruction to another model interface still requires its explicit semantic
operations and laws; the closed correspondence above alone is not that
transport. Literal MM0/catalogue adequacy is established below.
Full original-PTS soundness therefore needs a more restricted fragment
interface; neither removing essential axioms nor adding guards is silently
identified with the original full theory.

[GuardedFiniteCarriers.v](GuardedFiniteCarriers.v) supplies fixed finite
positional carriers for original annotated syntax, with explicit node-count,
tree-depth and universe-alphabet bounds and one overflow value. Application,
product, lambda and substitution are total, including scope-changing binder
operations. Exactness requires the result to fit as well as the inputs;
none of these guards mentions typing or semantic soundness.

[GuardedHornFragments.v](GuardedHornFragments.v) independently bounds proof
height and all displayed atom costs. It computes sufficient budgets from
source proof trees, proves finite-family coverage, and advances every guarded
rule from stratum h to h+1. A counterexample shows why closure at the same
height would be false even with zero syntax costs.
[GuardedHilbertModels.v](GuardedHilbertModels.v) instantiates this construction
with the six original Hilbert rules on genuinely finite syntax/judgment
domains. All semantic valuations satisfy the staged rules, overflow cannot
be typed, and every semantic Void fibre is empty. Encoded queries exactly
reflect bounded catalogue derivability. Its qualitative auxiliary rule graphs
retain original beta/conversion meaning; finiteness alone does not make
those graphs executable. This module's coverage is for catalogue proofs; the
separately checked closed original-typing correspondence is described above.

[GuardedBetaGraphs.v](GuardedBetaGraphs.v) computes all original one-beta
successors, including annotation reductions, and exact finite bounded
reduction/common-reduct graphs. Every path state is guarded. All original
finite reduction/conversion witnesses admit numerical bounds; composition
adds path budgets instead of falsely closing a fixed cutoff transitively.
[GuardedHilbertTables.v](GuardedHilbertTables.v) uses those graphs to enumerate
every finite parameter tuple of all six Hilbert rule forms, for selected
numerical catalogue instances. Admission checks syntax and reduction witnesses,
not typing. Its finite least model, Boolean rule graph, all-valuation schema
correspondence, universal Void exclusion and rank-at-most-four native
satisfaction certificate are unconditional. Deductions compile to original
PTS terms. Unlike the staged model, finite saturation does not impose a
proof-height cutoff. These bounds are not a host-memory theorem.

[GuardedHilbertCoverage.v](GuardedHilbertCoverage.v) proves monotonicity in
syntax/path budgets and selected labels, then exact union coverage: a closed
judgment is derivable in the independent catalogue iff one executable finite
fragment answers true. A finite family of proofs shares one budget, including
every reduction-witness state. True queries are represented without overflow.
This coverage theorem does not supply uniform internal reflection; the
external Void exclusion still uses native canonicity. Closed original-typing
completeness is a separate accepted result, not a premise hidden in this model.

[MM0GuardedQuantification.v](MM0GuardedQuantification.v) separately defines
literal MM0 size/depth guards, computed whole-proof budgets, exact guarded
all-valuation grounding/checking and rank-at-most-four native satisfaction
certificates. Its structural representation premise reduces to exact decoding,
not desired typing or consistency. Universal Void denials are not guarded away.

[MM0NativeSyntax.v](MM0NativeSyntax.v) proves injective quotation, exact scoped
decoding and agreement with original renaming/substitution at arbitrary binder
cutoffs. [MM0ComputationalAdequacy.v](MM0ComputationalAdequacy.v) proves both
directions for all nine literal computational graph predicates on sorted ground
inputs. [MM0NativeReduction.v](MM0NativeReduction.v) reconstructs native
reduction from raw reduction starting at a quoted term, deriving endpoint scope,
and proves exact conversion and bounded-witness correspondence.

[MM0CatalogueAdequacy.v](MM0CatalogueAdequacy.v) and
[MM0CatalogueRealization.v](MM0CatalogueRealization.v) identify the 17 numerical
MM0 row families with exactly the 65 native catalogue shapes, in both
directions of independent source derivability, not just evaluator tests.
[MM0HilbertAdequacy.v](MM0HilbertAdequacy.v) then proves literal MM0 Hilbert
derivability iff independent native catalogue derivability. Every raw source
Hilbert proof reconstructs a closed original native term and type; scoping and
native typing are conclusions, not source admission requirements.

[MM0GuardedSyntaxAlgebra.v](MM0GuardedSyntaxAlgebra.v) constructs actual finite
MM0 expression carriers with overflow and all nine total operations. The guard
checks all declared sorts, substituted variable values and premise/head
arguments against numeric size/depth bounds, under every semantic valuation.
It discharges exact decoding without typing or consistency premises.
[MM0GuardedReflection.v](MM0GuardedReflection.v) reflects every accepted query
to an independent source derivation and proves exact source/finite-fragment
union coverage, with faithful decoding of true queries.

For every N>=5 and d>=3, MM0HilbertAdequacy proves unconditional finite-model
existence for all 55 **guarded** schemas (or any selected subset), retaining
the **unguarded** universal Void denial. Void is represented without overflow;
the universe query is true. Native satisfaction-certificate types have rank<=4.
The proof uses source reflection, native catalogue soundness and external
canonicity. The depth d counts MM0 constructor depth, not PTS type rank.
This is not a model of the unguarded full55 theory, uniform internal reflection
or an independent consistency proof. The closed original/Hilbert
correspondence does not remove the fragment guards.

[HornProofEncoding.v](HornProofEncoding.v) independently represents a fixed
finite Horn theory/query by quantifying one rank-one proposition per atom,
followed by its selected clause handlers. The proof type has rank at most
three and contains no truth table or model. [HornProofRealization.v](HornProofRealization.v)
compiles every source proof and checks clause introduction from arbitrary
encoded premise inhabitants. [GuardedFiniteSupport.v](GuardedFiniteSupport.v)
provides faithful finite indexing, exact derivability/model/checker transport,
and coverage of every guarded semantic valuation and universal Void atom.

[HornInternalSoundness.v](HornInternalSoundness.v) constructs an actual
original-PTS function from this independent proof type to the query's
truth proposition, for ANY inhabitant of the encoding. Its type has rank<=4.
The generic consumer's typing uses model validity, not canonicity or a
restriction to generated codes. External native canonicity separately proves
inhabitation iff finite derivability. [MM0GuardedInternalReflection.v](MM0GuardedInternalReflection.v)
discharges positive model validity for each fixed guarded fragment, supplies
internal refuters for every Void query at N>=5,d>=3, and proves source-code
realization and exact union coverage with faithful decoding. The positive
proof encoding contains no denial constructors; denials are enforced by
the refuters. Their Void specialization still relies on external canonicity.

[IndexedHornEncoding.v](IndexedHornEncoding.v) makes the query an internal
Church code and quantifies one predicate on that code type. This independent
proof family has rank three. [IndexedHornRealization.v](IndexedHornRealization.v)
gives explicit typed bridges at canonical queries, arbitrary-premise clause
introduction and exact closed inhabitation iff finite derivability.
[FiniteTypeDispatch.v](FiniteTypeDispatch.v) realizes a finite family of
types using a rank-zero Church selector, with exact forward beta reduction.
[IndexedHornSoundness.v](IndexedHornSoundness.v) supplies the actual uniform
consumer `Π q : Code. IProof q → truthFamily q`, whose type has rank four.
Both arguments can be arbitrary original typed terms, including open ones;
generic consumer typing needs no selector canonicity.
[MM0IndexedReflection.v](MM0IndexedReflection.v) specializes it to each fixed
guarded fragment and all its supported canonical queries, including Void.

[MM0GuardProvenance.v](MM0GuardProvenance.v) independently computes raw
constructor observations and structural guards. Overflow remains distinct
from every source tree. Active clauses reconstruct selected source rules
and sorted substitutions; inactive clauses are tautologies. Every raw proof
reflects to a genuine literal source derivation, despite observation aliases,
and every source derivation is covered at finite computed budgets.

[IndexedHornTransport.v](IndexedHornTransport.v) constructs actual internal
proof-to-proof translations across finite atom maps preserving selected
clauses. Its rank-four consumer accepts arbitrary open queries and proofs,
without canonicity. [MM0InternalDecoder.v](MM0InternalDecoder.v) applies it
to semantic-to-raw decoding, with both supports fixed before the query;
the output is an independent raw proof, not merely a truth certificate.
Composition with raw least-model soundness is separately typed at rank four.

[FiniteGeneratedCodes.v](FiniteGeneratedCodes.v) gives independent canonical
generation evidence `Enum_r(q)` and genuine dependent finite case analysis.
It contains no desired guard property or model. Its type has rank at most
`max(3,r+1)` and its consumer type at most `max(4,r+2)`.
[FiniteMapCoherence.v](FiniteMapCoherence.v) uses `Enum_3` to prove internal
finite-map composition, identity and retraction in rank-one Leibniz equality,
with consumer type rank at most five. Bare-code exhaustiveness, cumulativity
between generation ranks and native conversion are not inferred.

[MM0InternalGuard.v](MM0InternalGuard.v) realizes the independently specified
raw guard graph: `Enum_1(q)` produces a graph proof, while separate `Enum_3(q)`
evidence proves that its input projection equals q and its Boolean projection
equals the guard table. The corresponding type ranks are four and five.
Canonical accepted graph proofs externally reconstruct actual selected rules,
sorted substitutions and numerical guards; wrong answers are uninhabited.
The sentinel is rejected and failed source instances remain tautologies.
Both Boolean answers occur in support, not as extra inference axioms.

Arbitrary-query/arbitrary-proof soundness and proof-preserving decoding for
each fixed finite fragment are internal. Fixed guard tables have internal
graph and coherence certificates with the explicit generation inputs above.
The fragment/budgets/tables remain external parameters; a recursive raw-tree
interpreter returning source/substitution records and one budget-polymorphic
PTS correctness theorem remain open. External closed-source exactness and
Void exclusion retain native canonicity. No generated-code-size or runtime
bound is added by these type-rank results.

Contexts and substitutions precede types and terms. `Sub Γ Δ` replaces
Δ-variables by terms in Γ. The supporting [source-only view](agda/TargetView.agda)
computes `ctxOf` and proves round trips for the dependent-core signature;
it is not a second source-indexed QIIRT.

The tested Agda toolchain is 2.8.0 (`3d04bac`) with Cubical v0.9 at
`b150186d2544e7efeddd31e5d14a8b9ecbb100f7`. With that checkout available:

For incremental feedback, use the reusable development checker:

```sh
AGDA_BIN=/path/to/agda CUBICAL_DIR=/path/to/cubical \
  bash tools/check-agda-dev.sh ContextualGraphExamples.agda
```

It retains dependency interfaces, bounds each run, reports progress and logs
launch/completion with monotonic elapsed time. Record result retrieval
separately when diagnosing a gap. This is not fresh acceptance.
For the first large-target check in an empty cache, explicitly allow the
dependency build with `PTSRK_AGDA_SECONDS=900`; later probes default to 180.
Work on one proof obligation at a time; after repeated resource failures,
isolate or profile the failing interface before another full candidate.
Keep one source/driver snapshot per version and compact run records, not a
full archive per probe. Retrieve active sessions before starting more work.
Once the candidate stabilizes, run the unchanged fresh acceptance checker:

```sh
AGDA_BIN=/path/to/agda CUBICAL_DIR=/path/to/cubical \
  bash theories/CombinatoryLogic-rk/check-agda.sh
```

Build the note/PDF only when its prose or displayed source excerpts change.
Keep handoffs concise and link to the detailed evidence.

The script copies the sources into a fresh directory, isolates compiler
data/configuration, ignores interfaces and checks the complete import closure
with `--safe`. Cubical mode is specified in source pragmas, not globally.
The complete import closure is checked with the pinned toolchain;
see [EVIDENCE.md](EVIDENCE.md) for the latest source-specific result.
The latest acceptance scope and exact times are recorded in
[EVIDENCE.md](EVIDENCE.md), including unsuccessful compiler probes.
The complete equality-extended native fold passed fresh676-module checking
on28 October2026,19:59:00–20:28:39UTC (1779.006s), exit0/zero warnings.
The later concrete Readout/Operations, obstruction and actual natural facade
are included in the final fresh743-module check: 21:02:52–21:32:29UTC,
1777.125s, exit0/zero warnings. Every project module was checked; all staged,
copied and live hashes agree. These scopes are distinguished in
[EVIDENCE.md](EVIDENCE.md); earlier raw logs retain their original paths.
No postulates, holes, disabled termination/positivity checks or unsafe paper
recursors are imported. Structural coherence and S annotation guards are
proved, as is application naturality for canonical certificate reindexing.
K/P/S beta guards are derived from ordinary typed inputs; arbitrary semantic
application certificates are unique. The Strong source has complete native
interpretation and the displayed adequacy stated above. The older weak
signature remains a reference interface. The supporting
[dependent-core signature](agda/Combinatory.agda),
[canonical annotation guards](agda/SCanonical.agda) and
[guard irrelevance](agda/SGuardIrrelevance.agda) remain checked independently.
These QIIRT signatures alone do not establish an interpretation in the native
calculus. The separate [NativeTyping.agda](agda/NativeTyping.agda) reproduces
its syntax-based typing and rank relations; the `Native*` modules prove the
metatheory used by the normalizer without assuming a QIIRT interpretation.
The current aggregate and source-preservation results, exact commands and
failed diagnostic attempts are recorded in [EVIDENCE.md](EVIDENCE.md).

The [MM0 specification](CombinatoryPTS-rk.mm0) presents the full **65-shape
Hilbert system**, not just the four-family core. It is included verbatim in
the note's appendix, with its rules explained under “A complete Hilbert presentation”.
This is a first-order Horn presentation with four strict sorts (`nat`, `tm`,
`tel`, `judgment`), interpreted by finite syntactic derivations. It does not
assert that arbitrary first-order models are initial or standard.

`lift`, `sub` and `red` explicitly implement de Bruijn shifting, binder-aware
substitution and original annotated beta reduction. `form e L D E M T` is
only a syntax-building graph: it folds a fixed ranked telescope `L` over
`D:E`, using `e` initial lambdas and then products. Only the fixed `ax` rows
can introduce Hilbert axioms; there is no general typing rule for `form`.
Numerical parameters, finite prefixes and exposures generate exactly
P11/I7/K17/S30, omitting the locally redundant K13. No native typing oracle,
arbitrary-body scheme, eta law or arbitrary-telescope scheme is added.
The scheme count is a count of templates, not distinct numerical instances.

For ground syntax, induction on the computational graph derivations gives
their intended operations. `prefix` bounds its output by the input length;
`form` bounds the exposure by that length. The fixed rows then reproduce the
catalogue subjects and declared types (S's ranks use associativity of max).
The final six rules are the independent Hilbert rules; conversion uses an
original common beta reduct. These correspondences are machine-checked for
the independent Rocq transcription of all55 literal schemas; the separate
textual comparison is not a verified MM0 parser. In MM0, `axiom`
specifies these rules, not new Rocq assumptions. An MM0 derivation certifies
a typing judgment; the PTS term in its subject position is the object-level
proof of the type in its second position.

With `mm0-rs` and the independent reference checker `mm0-c` on `PATH`, run:

```sh
bash theories/CombinatoryLogic-rk/check-mm0.sh
```

Alternatively set `MM0_RS` and `MM0_C` to the two executable paths. The
tested upstream commit is `0d414c0bfdaaeb7fea571895127abc1fa5a3d956` of
[digama0/mm0](https://github.com/digama0/mm0). The script checks both the
specification and the [local proof regressions](../../docs/direct-r-handoff/verification/combinatory-mm0-2026-10-22/CombinatoryPTS-rk-examples.mm1)
against that same public specification. A checked axiom-only specification
does not establish consistency, source completeness or adequacy; the local
proof examples are regressions, not all-index correspondence proofs. The
separate full arithmetic metatheory is checked by
`bash theories/CombinatoryLogic-rk/mm0/check-correspondence.sh`; its accepted
closed correspondence and native interpretation are recorded above.
MM0 highlighting uses a local `listings` language; Agda uses Pygments with
DejaVu Sans Mono with a Latin Modern Math fallback for mathematical delimiters.

- [SK.v](SK.v): intrinsic open SK codes, original typed expansions,
  annotation-preserving bracket abstraction, beta-conversion faithfulness
  and rank-typed Church arithmetic for the simply typed fragment.
- [SKNativeCanonical.agda](agda/SKNativeCanonical.agda): native-beta faithful
  reference normalization and quotient, with decidable conversion/equality.
- [SKSource.agda](agda/SKSource.agda) and
  [SKSourceEquality.agda](agda/SKSourceEquality.agda): intrinsic simple-type
  source syntax, native typing, exact pass commutation and injective erasure.
- [SKSourceRank.agda](agda/SKSourceRank.agda): syntax-only sufficient native
  redex-rank budgets, with zero budget for normal sources.
- [SKSourceNormal.agda](agda/SKSourceNormal.agda): total intrinsic source
  normalization with automatic rank, native reduction, beta coherence and
  reflection, normal-output identity, idempotence and budget independence.
- [SKBracket.agda](agda/SKBracket.agda) and
  [SKCanonicalNormal.agda](agda/SKCanonicalNormal.agda): deterministic
  beta-correct bracket abstraction and irreducible compiled normal outputs.
- [SKCanonical.agda](agda/SKCanonical.agda): actual canonical SK trees and
  normal forms, native-beta quotient isomorphism, total canonical application
  and independent checking composed with canonicalization.
- [SKCanonicalExamples.agda](agda/SKCanonicalExamples.agda): definitional
  computation regressions and preserved distinction from function eta.
- [SKBracketSize.agda](agda/SKBracketSize.agda): exponential bracket-compilation
  atom bound and `4^(tower d N)` bound for the complete canonical output;
  not a payload, workspace or runtime bound.
- [SKDirectSoundness.agda](agda/SKDirectSoundness.agda): general forward native
  semantics of direct weak evaluation and safe canonicalizer preprocessing.
- [SKDirectGround.agda](agda/SKDirectGround.agda): direct native-beta canonical
  normalization, application and conversion decision at ground output type.
- [SKDirectBoundary.agda](agda/SKDirectBoundary.agda): canonical inputs whose
  function-valued weak result is not canonical, with four versus eight atoms.
- [CanonicalAlgebra.agda](agda/CanonicalAlgebra.agda): computed type fibres,
  proved retraction/isomorphism, normalized application and native typing,
  using ordinary Sigma types rather than a dependent IIRT.
- [NormalizedSubstitution.agda](agda/NormalizedSubstitution.agda) and
  [NormalizedFamilies.agda](agda/NormalizedFamilies.agda): normal dependent
  substitutions, types and inhabitants; original typing, exact beta
  correspondence, normalized action and proved category/functor laws.
- [NormalizedComprehension.agda](agda/NormalizedComprehension.agda): context
  projection, normal weakening/variables, dependent pairing/lifting and
  comprehension/naturality laws without function eta.
- [NormalizedProducts.agda](agda/NormalizedProducts.agda): universe decoding,
  dependent products/abstraction, total normalizing application and original
  beta/substitution-naturality laws, including dependent reindexing.
- [NormalizedInference.agda](agda/NormalizedInference.agda): computed normal
  types/ranks from mere original typing, exact typed fibres and witness
  independence; certified normal conversion/type checking.
- [NormalizedContexts.agda](agda/NormalizedContexts.agda): genuine IR contexts
  with decoded length/context, normal declarations, computed types and
  normalization requiring no chosen well-formedness witness.
- [NormalizedContextAdequacy.agda](agda/NormalizedContextAdequacy.agda):
  injective decoding, context sethood, exact normal-context correspondence,
  arbitrary well-formed telescope normalization and original typing/fibre
  preservation and reflection.
- [NormalizedNaturalModel.agda](agda/NormalizedNaturalModel.agda): common
  substitution direction, computed rank/type fibres and their isomorphism,
  type-preserving substitution, action laws, universe decoding and dependent
  apply-and-normalize; three closed code-projection regressions.
- [NativeCombinators.agda](agda/NativeCombinators.agda): exact native dependent
  S/K/P realizations, original typing/sorting, normality, all seven native S
  telescope guards, saturated beta laws and substitution-invariant atoms.
- [NormalizedModelAtoms.agda](agda/NormalizedModelAtoms.agda): exact typed
  semantic atoms, code-projection computations and substitution naturality.
- [NormalizedModelComprehension.agda](agda/NormalizedModelComprehension.agda):
  guarded semantic comprehension and derived rank/type guards.
- [NormalizedModelCoherence.agda](agda/NormalizedModelCoherence.agda): dependent
  product/rank injectivity and arbitrary semantic application-certificate
  independence, with original typing/beta soundness.
- [NormalizedModelLogical.agda](agda/NormalizedModelLogical.agda): universe,
  decoding, product and arbitrary-certificate application naturality,
  including computed ranked result types.
- [NormalizedModelLifting.agda](agda/NormalizedModelLifting.agda): equality
  of native lifting and guarded pairing in the common interface.
- [NormalizedModelLiftLaw.agda](agda/NormalizedModelLiftLaw.agda): exact literal
  `fstS id` lift/pair equality and product substitution, for arbitrary guards.
- [NormalizedModelApplication.agda](agda/NormalizedModelApplication.agda):
  the exact singleton-substitution result formula for arbitrary valid guards.
- [NormalizedModelBeta.agda](agda/NormalizedModelBeta.agda): derived semantic
  application certificates, typed application-tree evaluation and K/S/P laws.
- [NormalizedModelProductLaw.agda](agda/NormalizedModelProductLaw.agda):
  derived opened-family guards and the literal arbitrary-certificate beta-P law.
- [IdentitySubstitutionInterpretation.agda](agda/IdentitySubstitutionInterpretation.agda):
  total, functional displayed interpretation of the minimal universe/decoding
  and identity-substitution point signature, with computed-type compatibility.
- [UniverseQuotientInterpretation.agda](agda/UniverseQuotientInterpretation.agda):
  total native displayed interpretation of the minimal universe/identity
  quotient including `El-univ`, with coherent interpretation of that path.
- [DisplayedImages.agda](agda/DisplayedImages.agda): truncated relational
  images and preservation of totality/functionality/contractible fibres.
- [ContextualGraphInterpretation.agda](agda/ContextualGraphInterpretation.agda):
  independent contextual structural source and its native displayed interpreter.
- [ContextualGraphExamples.agda](agda/ContextualGraphExamples.agda):
  nonidentity substitution and dependent context/type code computations.
- [NormalizedModelClassifierCodes.agda](agda/NormalizedModelClassifierCodes.agda):
  literal lifting/application code laws and the initial S telescope guard.
- [NormalizedModelNormalApplication.agda](agda/NormalizedModelNormalApplication.agda):
  already-normal native applications and agreement of value/type/decoding.
- [NativeBidirectional.agda](agda/NativeBidirectional.agda): raw original-PTS
  inference, type/context checking and complete rejection, including nine
  executable dependent/conversion regressions.
- [NormalizedExamples.agda](agda/NormalizedExamples.agda): dependent type
  substitution, polymorphic application, comprehension and IR regressions.
- [Combinatory.agda](agda/Combinatory.agda): independent dependent-SK/product
  QIIRT with computed types, numerical atom families and guarded equations.
  This is a signature, not a dependent-completeness theorem.
- [CombinatoryApplication.agda](agda/CombinatoryApplication.agda): canonical
  application-certificate reindexing, derived naturality guards and actual
  term/type identity/composition paths, without changing the QIIRT equations.
- [CombinatoryLogical.agda](agda/CombinatoryLogical.agda): canonical K/P
  instantiation and beta guards derived from ordinary typed inputs.
- [CombinatoryTransport.agda](agda/CombinatoryTransport.agda): dependent
  annotation congruence, result-guard transport and finite spine reindexing.
- [CombinatorySLogical.agda](agda/CombinatorySLogical.agda): derived dependent
  codomain square, saturated S spine and full typed-fibre beta equality for
  arbitrary typed telescope substitutions.
- [FiniteSyntax.agda](agda/FiniteSyntax.agda) and
  [NormalForms.agda](agda/NormalForms.agda): original annotated scoped syntax,
  IIR normal forms, exact correspondence with raw normality, and exact-length
  and size-bounded normal families.
- [FiniteBounds.agda](agda/FiniteBounds.agda),
  [ExponentialBounds.agda](agda/ExponentialBounds.agda) and
  [FiniteCarriers.agda](agda/FiniteCarriers.agda): elementary capacity
  inequalities, concrete finite syntax codes, and injective cardinality bounds.
- [BoundedReduction.agda](agda/BoundedReduction.agda),
  [RawSizeBounds.agda](agda/RawSizeBounds.agda),
  [BoundedTrace.agda](agda/BoundedTrace.agda) and
  [FiniteTrace.agda](agda/FiniteTrace.agda): annotated substitution and greedy
  reduction, soundness, bounds on every single-beta intermediate, and actual
  finite-indexed walks. These raw theorems do not assert typed normality.
- [NativeTyping.agda](agda/NativeTyping.agda) and
  [TypedNormalFibres.agda](agda/TypedNormalFibres.agda): original PTS typing,
  semantic redex ranks and finite typed-normal fibres.
  [FiniteApplication.agda](agda/FiniteApplication.agda) and
  [TypedApplication.agda](agda/TypedApplication.agda): raw bounded attempts
  and total typed application, respectively, with exact dependent output
  typing and finite cardinality. [ApplicationExamples.agda](agda/ApplicationExamples.agda)
  checks dependent application, converted inputs and annotation reduction.
- [NativeAlgebra.agda](agda/NativeAlgebra.agda),
  [NativeSubstitution.agda](agda/NativeSubstitution.agda),
  [NativeConfluence.agda](agda/NativeConfluence.agda),
  [NativeInversion.agda](agda/NativeInversion.agda) and
  [NativePreservation.agda](agda/NativePreservation.agda): binder algebra,
  weakening/substitution, confluence, type uniqueness and exact preservation.
- [NativeRanks.agda](agda/NativeRanks.agda),
  [NativeSafety.agda](agda/NativeSafety.agda),
  [NativeDescent.agda](agda/NativeDescent.agda),
  [NativeRankPreservation.agda](agda/NativeRankPreservation.agda) and
  [NativeNormalization.agda](agda/NativeNormalization.agda): original
  rank bounds, substitution safety, strict descent, single-step rank
  preservation and total normalization with uniqueness/idempotence.
- [NativeRankCoverage.agda](agda/NativeRankCoverage.agda): computes a sufficient
  semantic redex-rank bound and normalizes every original typed term in a
  well-formed context without an external rank witness.
- [NativeCertificates.agda](agda/NativeCertificates.agda) and
  [CertificateContexts.agda](agda/CertificateContexts.agda): independent
  decidable proof, context and valuation certificates, native soundness and
  certificate completeness for all six original rules.
- [NativeValuations.agda](agda/NativeValuations.agda) and
  [ContextualNormalization.agda](agda/ContextualNormalization.agda): original
  substitution/comprehension laws, normalized interpretation, conversion,
  witness independence and composition coherence.
- [FragmentAlphabet.agda](agda/FragmentAlphabet.agda) and
  [AlphabetCoverage.agda](agda/AlphabetCoverage.agda): coherent injective
  alphabet maps and exact finite coding of native terms/contexts/valuations.
- [FragmentUniverses.agda](agda/FragmentUniverses.agda),
  [FragmentInterpretation.agda](agda/FragmentInterpretation.agda) and
  [FragmentPackages.agda](agda/FragmentPackages.agda): finite type/value,
  context and substitution carriers, joint package bounds and automatic
  coverage at computed grades.
- [FragmentModelSoundness.agda](agda/FragmentModelSoundness.agda): independently
  checked contextual interpretation with exact typing and finite packaging.
  [FragmentModelExamples.agda](agda/FragmentModelExamples.agda) tests closed
  and dependent/open substitutions, recovery and malformed-input rejection.
  [NativeCanonicity.agda](agda/NativeCanonicity.agda) proves external Void
  exclusion and certificate rejection, not internal self-consistency.
- [NativeCanonicity.v](NativeCanonicity.v): external original-PTS Void
  exclusion by canonical forms and the existing automatic normalizer.
- [GroundHornConsistency.v](GroundHornConsistency.v): genuine negative
  Horn constraints, consistency-sensitive least models, consequence reflection
  and constructive finite proof support.
- [HilbertGrounding.v](HilbertGrounding.v): exact independent grounding of
  the six catalogue rules, unconditional constrained-model existence and
  empty Void fibres in every constrained model.
- [FiniteHorn.v](FiniteHorn.v) and [HilbertFiniteModels.v](HilbertFiniteModels.v):
  executable exact finite saturation, denial checking, signed-diagram formula
  reflection, and the concrete Void-excluding Hilbert instance.
- [FiniteHornChurch.v](FiniteHornChurch.v): typed original-PTS finite query,
  formula and denial programs, with exact external beta correspondence.
- [FiniteUniversalHorn.v](FiniteUniversalHorn.v): exhaustive finite semantic
  grounding and exact universal-constraint checking for supplied candidate
  domains/rule interpretations, not general PTS model existence.
- [FiniteModelBoundary.v](FiniteModelBoundary.v): the constructive finite
  total-untyped-K equality obstruction, not a no-go for directed/typed models.
- [FiniteNativeModelBoundary.v](FiniteNativeModelBoundary.v): distinctness
  of all Church selectors in a full native-sound model, impossibility of a
  finite ungraded term carrier, and finite-test cardinality lower bounds.
- [FiniteAlgebraSearch.v](FiniteAlgebraSearch.v) and
  [FiniteOperationAlgebras.v](FiniteOperationAlgebras.v): exhaustive finite
  total-operation search, exact table counts and no fallback on semantic rows.
- [MM0FiniteSignature.v](MM0FiniteSignature.v),
  [MM0FiniteAxioms.v](MM0FiniteAxioms.v) and
  [MM0FiniteSearch.v](MM0FiniteSearch.v): checked sorted literal schemas and
  complete constructor/predicate model decision at fixed sort cardinalities.
- [MM0ProjectionModel.v](MM0ProjectionModel.v): explicit all-valuations model
  of the precisely specified weaker subtheory, with counterexamples to the
  two omitted base axioms; not full native PTS soundness.
- [FiniteModelRealization.v](FiniteModelRealization.v) and
  [FiniteModelSoundness.v](FiniteModelSoundness.v): literal rank-bounded PTS
  satisfaction certificates and recursive deduction translation.
- [MM0SyntaxSoundness.v](MM0SyntaxSoundness.v): first-order substitution,
  independent source proof trees, semantic soundness and computed grounding.
- [MM0InternalSoundness.v](MM0InternalSoundness.v): exact native certificates
  for actual selected schemas, successful-search realization and an
  unconditional certificate for the explicit weaker two-element model.
- [FragmentEmbeddings.agda](agda/FragmentEmbeddings.agda),
  [FragmentApplication.agda](agda/FragmentApplication.agda) and
  [FragmentMachineSoundness.agda](agda/FragmentMachineSoundness.agda): finite
  typed normal fibres, coherent embeddings, dependent application and
  original soundness of finite-state execution; not a full model hierarchy.
- [Core.v](Core.v): I, K, dependent S and product combinators, plus an optional
  dependent K; original typings, exact type ranks and beta laws for all indices.
- [Presentation.v](Presentation.v): binder-free subjects, independent typing
  soundness and weak-reduction simulation. Types retain original PTS syntax;
  equality is annotated beta conversion of expansions. Completeness is not claimed.
- [FiniteBasis.v](FiniteBasis.v): no finite collection of fixed typed
  combinators is beta-complete, even with every original universe atom available.
- [ProductCatalogue.v](ProductCatalogue.v): all eleven Bunder–Dekkers product
  schemes, exact original typings/type ranks, literal type/exposure closure,
  and typed four-core compilation with beta recovery for P4 and P5.
- [Hilbert.v](Hilbert.v): independent Hilbert derivations and applicative proof
  codes, with soundness and typed forward-beta extraction for any separately
  verified catalogue.
- [ProductHilbert.v](ProductHilbert.v): the concrete I/K/S plus eleven-product
  catalogue discharges that premise, proving unconditional soundness and
  applicative recovery for this subcatalogue.
- [IdentityCatalogue.v](IdentityCatalogue.v),
  [ConstantCatalogue.v](ConstantCatalogue.v) and
  [SubstitutionCatalogue.v](SubstitutionCatalogue.v): seven I, eighteen K and
  thirty S shapes; all-index original typings, exact ranks and literal
  declared-type/product-exposure closure. K18 is a conservative extra shape,
  not an identification with the paper's unlisted seventeen K shapes.
- [CatalogueHilbert.v](CatalogueHilbert.v): combines all 66
  shapes; internally derives every declared type and exposed product scheme,
  with original soundness and typed forward-beta proof-code extraction.
- [CatalogueEconomy.v](CatalogueEconomy.v): removes one redundant K shape to
  give an explicit **65-shape** numerical catalogue, with exactly the same
  Hilbert derivability as the 66-shape system. Its source-PTS completeness is
  not a Rocq theorem; this equivalence does not preserve shortness measures.
- [ContextualHilbert.v](ContextualHilbert.v): independent contextual H+ with
  no abstraction/product rule or native typing premise; context validity,
  internal start and variable lemmas, convertible-domain application, and
  empty-context equivalence with the 65/66 systems.
- [ContextualSubstitution.v](ContextualSubstitution.v): simultaneous and
  single-variable substitution with H+-certified images, entirely internally.
- [ProductExposure.v](ProductExposure.v): literal subject/type-prefix
  compatibility of catalogue exposure and its forward beta simulation through
  arbitrary application spines, preserving all annotations. This does not
  select or type an exposed head for an arbitrary derived product.
- [CatalogueShapes.v](CatalogueShapes.v): exactly seven neutral-headed
  catalogue cases; each contracted body has fewer application nodes than
  arguments consumed. Other terminal bodies are universes or products.
- [HilbertAbstraction.v](HilbertAbstraction.v): exact I/K abstraction,
  product formation from a supplied family abstraction, and dependent-S
  application abstraction from supplied type-family abstractions. Their
  general existence is not assumed or proved here.
- [HilbertReplay.v](HilbertReplay.v): acyclic application programs over shared
  premises, H+ elaboration, and the local six-to-three dependent-S contraction
  at the same exact type, with forward original beta reduction.
- [QuantitativeNormalization.v](QuantitativeNormalization.v): deterministic
  greedy-pass sequentialization with bounds on every intermediate, preservation
  of the global redex-rank bound, an outer-rank counterexample, and normalized
  dependent application with elementary peak-size/abstract-cost bounds.
- [KnuthBounds.v](KnuthBounds.v): tetration and comparison of the executable
  binary-tower bounds with the note's Knuth double-arrow bounds.
- [FiniteNormalForms.v](FiniteNormalForms.v): beta preservation of the input
  label alphabet, complete finite syntax/normal enumerations and elementary
  capacities, normalized-application membership, and the rank/length-only
  finiteness counterexample. Bounds count syntax, not typing-proof objects.
- [GroundHorn.v](GroundHorn.v): positive Horn kernel and least-model
  consequence. Its all-true model is not consistency-separating; the
  strengthened constrained target and concrete Hilbert grounding are above.

The library depends on the original kernel, normalization development and
the shared Interpretation_of_R equality routine. It does not import either
arithmetic interpretation, the interpreter or a set model.
The staged CI driver includes this library's audit. The note separates the
mathematical Bunder–Dekkers argument from kernel verification. The remaining
Rocq obligation is arbitrary major-chain shortening with a valid sharing
measure, then length-controlled product exposure, internal type correctness
and deduction admissibility. Neither ordinary tree size nor maximum proof
height handles S's duplicated minor premise. No theorem assumes these missing
results as its own premise. The canonical SK result covers the simply typed
surface. Rocq counterparts of the later Agda dependent compilation,
canonical evaluation and Strong adequacy remain separate obligations. The
checked simple SK atom-output bound alone does not supply those results.
The Agda `PTSNormal`/`PTSNaturalAdequacy` interfaces and selected-encoding
cost bounds described above should not be attributed to this older SK proof.

In the pinned environment described in [DirectR-CI](../../docs/DirectR-CI.md):

```sh
dune build @theories/CombinatoryLogic-rk/audit
bash theories/CombinatoryLogic-rk/build-note.sh
```

Use a fresh absolute Dune build directory to regenerate assumption reports.
The focused [audit script](../../docs/direct-r-handoff/verification/combinatory-guarded-fragments-2026-10-23/AUDIT.sh)
checks all 50 Rocq modules, builds pristine upstream and compares complete
recursive kernel assumption inventories. Fresh compilation and recursive
kernel checking pass with 693 own closed reports (195 new) and no additional
inherited assumptions. The archival whitespace gate was repaired separately;
the final checks retain the exact raw logs and verify unchanged proof sources.
See [EVIDENCE.md](EVIDENCE.md) for actual verification and limitations.
