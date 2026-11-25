# PTS-rk, second paper: presentations and bounded self-interpretation

Status: active proof development against the contracts below. Checked
components are distinguished from the remaining full-presentation goals.
Preserve the original annotated PTS, beta-only conversion, rank discipline
and typing judgment throughout.

## Six deliverables

The first three deliverables use three principal Agda interfaces. `PTSNatural`,
`PTSNormal` and `PTSFragments` now exist with checked adequacy libraries and
the fixed-grade realization/extraction results recorded in EVIDENCE.md.
Shared proof libraries may remain, but report the
whole dependency footprint: small interfaces alone are not an economy result.

The [goals 4–5 audit and work plan](GOALS45-AUDIT.md), updated 30 October,
records completed closed Hilbert/MM0 correspondence alongside the Strong
presentation. Agda, PA/MM0 and Rocq's standard-N arithmetic interpretation
are separately checked; no cross-kernel proof importer or internal consistency
inhabitant is claimed. The fixed-fragment internal refuters remain available.
Goal 5 now has external all-source quantitative bounds, an independent
native resource domain with downward restriction, and a tower iterator.
Generation and low validity can be retained in a fixed-answer continuation at
the existing motive rank; a binary-checker constructor supplies a concrete
instance. The actual all-stage source checker, internal admission and exact
consistency-sentence comparison remain open. The
[current roadmap](../self_consistency/README.md#current-plan) now prioritizes
EA bounded soundness, first-order H transfer and the specified interpretation
for the ultimate consistency sentence. The full explicit-equality checker and
constructive compiler are checked. A separated resource bound permits
polynomial-height tower proof expansion with a separately small subject;
the exact arithmetic trace and compiler/rank/work bounds remain open.
The native alternative and fixed-fragment model results are retained. The
arithmetic route does not relabel them as a uniform native model/admission
theorem. This roadmap supersedes the historical component checkpoints below.

| Deliverable | Required interface and result |
| --- | --- |
| 1. `PTSNatural` | Intrinsically typed, binder-free natural-model QIIRT for full PTS-rk; `Con`, `Sub`, `Ty`, `Tm`, computed typing, equations, original-PTS adequacy, and a Church realization in PTS-rk. |
| 2. `PTSNormal` | Intrinsically typed, binder-free normal-form-first (Q)IIRT; recursive dependent application/normalization; closed beta-equivalent terms and types have definitionally identical canonical representations. |
| 3. `PTSFragments` | Cumulative rank/length-bounded indexed versions of (2); coherent embeddings, explicitly graded application, fixed-grade Church realization and extraction into native PTS-rk terms. |

4. A complete Hilbert-style logical presentation, with proofs as typed terms,
   the literal MM0 theory, and verified soundness/completeness correspondence.
5. Partial finite-fragment models, internal bounded soundness and an eventual
   PTS-rk proof of a specified sentence expressing absence of closed Void
   inhabitants, with the construction and correspondence verified in MM0.
6. An indexed PTS-rk self-interpreter supporting folds over source code,
   demonstrated by a typed CPS translation as well as evaluation.

These are six goals; the finite-fragment hierarchy and finite-model soundness
are related but distinct deliverables. A graded finite syntax carrier is not
automatically a finite first-order model under all valuations.

## Shared contract and design decisions

- **Original calculus.** Native expansion retains lambda annotations and
  original typing. No new primitives, eta, cumulativity or replacement typing
  relation. Cumulative fragment embeddings do not change universe rules.
- **Binder-free.** The three computational presentations have no object-level
  lambda abstraction constructor. Context extension and contextual codomains
  remain available. A source/native adequacy map may mention binders, but the
  normal-form evaluator itself should not rely on lambda expansion.
- **Definitional equality.** For concrete closed beta-equal inputs, the public
  normal representations and normalized type indices must reduce to the same
  Agda expressions without a supplied equality proof or cast. Prove general
  beta soundness/reflection separately. Quantified symbolic equalities remain
  mathematical propositions, not new Agda conversion rules. Equality of code
  projections alone is weaker than equality of whole proof-bearing values;
  the representation must resolve that distinction rather than silently
  dropping the stronger target. Test differing typing/conversion histories.
- **Intrinsic Church realization.** Specify the encoded sorts, rank of each
  interface, constructors, operations, typing evidence and treatment of paths.
  Raw Church trees do not encode a quotient or its dependent eliminator
  automatically. Distinguish a uniform code type from any rank-indexed
  decoding/fold interface; prove whatever uniformity is actually claimed.
- **Uniform complexity boundary.** The intended contrast is unrestricted
  external normalization versus fixed-grade internal normalization. Establish
  the non-encodability of a single fixed-rank uniform normalizing interface
  under explicit representation, decoding and cost assumptions. TOWER-hardness
  of conversion alone is not this theorem; apply-and-normalize needs its own
  reduction if a completeness claim is made. The repository checks the STLC
  reduction and operation-cost upper bounds, not the external hardness theorem
  or a machine-level complexity separation.
- **Source observability.** Keep quotation of intensional source syntax
  distinct from canonical semantic values. Arbitrary source folds need not
  descend through beta equality. A fold on the quotient must validate its
  equations; otherwise use retained source codes and prove semantic adequacy.

## Resource-indexed contract

Use whole-input rank and annotated-size budgets, either separately as `d,N`
or in a proved cofinal diagonal grade. State exactly which internal type/formation ranks are bounded,
including contexts, codomains, annotations and combinator instantiations;
derive the semantic redex-head bound required by normalization. For bounded
proof soundness, bound every certificate and conversion-witness component
too. Neither outer type rank nor the largest visible numeral alone suffices.

Bound universe/rank literals as part of `d`, or expose a separate finite
alphabet parameter with coherent inclusions. Fixed rank and node count with
unrestricted universe labels still give infinitely many codes. Size must
account for all annotations and encoded index payloads. Translate the existing
native-node estimates to the selected combinator encoding before reusing them.

For grades `g ≤ h`, construct embeddings preserving types, interpretation and
normalization, with identity/composition laws. Define application at a proved
output grade `AppGrade(gf, gx)`, accounting for subject and dependent result
type, rather than pretending that a fixed length bound is closed under
application. Exact-length fibres may be auxiliary; cumulative carriers use
length at most `N`. Cover each finite native input at an effectively found
grade, and prove native extraction commutes with embeddings and application.

For each fixed grade, generate actual PTS-rk types and terms for the carrier,
normalizing application and extraction, with explicit target ranks and size
bounds. Separate extraction of a *native syntax code* from internal unquotation
to an inhabitant of the represented dependent type; the latter is a separate
typed requirement, not supplied by a finite lookup table alone. Fix the
intended interface and prove both bridges wherever claimed. Generated
fixed-grade families are not one internally quantified all-grade evaluator.

## Milestones and acceptance gates

These are the staged contracts, including milestones already discharged.
Their current acceptance status is recorded in the next section.

1. **Freeze interfaces and theorem statements.** Fix the six deliverables,
   equality notion, substitution direction, grade and size measures, Church
   interfaces, extraction target, independent checker and consistency formula.
   Preserve the exact predicate-only target in the
   [consistency plan](../self_consistency/README.tex), unless a replacement is
   explicitly specified with a proved comparison. These contracts govern
   the implementation and its acceptance tests.

2. **Natural model and Hilbert/MM0 correspondence.** Complete original-PTS
   interpretation of the exact QIIRT constructors, guards and paths. Use the
   checked context adequacy, semantic comprehension, native dependent S/K/P
   realizations, canonical K/P/S instantiation, application naturality and
   semantic certificate uniqueness; these do not replace the literal mutual
   recursor. Its termination must be checked: the generic recursor in the
   cited CPP paper, Section 3.7, uses a termination override, which we do not
   adopt. A displayed interpretation must preserve computed rank-and-type
   fibres and every guarded path, not merely the point constructors.
   Prove original-source completeness, equality correspondence and the promised
   Church realization. Connect the complete Hilbert theory with literal MM0
   derivations. Acceptance means
   all schemes and rules, not selected closed examples or a new typing relation.

3. **Normal-first feasibility gate.** Prototype the fully dependent normal
   family and recursive apply-and-normalize together. Require positivity,
   termination, original typing, beta correspondence and closed definitional
   tests, including reductions inside types/annotations, polymorphic examples
   and distinct proof histories. Keep function eta distinct. Test the direct
   binder-free computation and compare total code/dependencies before replacing
   existing presentations. Do not substitute propositional paths for the
   requested definitional behaviour or hide normalization in quotient guards.

4. **Bounded cumulative models.** Restrict the successful interface from (3)
   to the explicit grades. Prove finiteness, coherent inclusions, coverage,
   graded application and normalized-type/extraction compatibility. Reconcile
   bounds for native nodes, combinator payloads and contexts. Any fixed finite
   semantic domain must satisfy precisely its selected guarded axioms under
   every valuation; partiality/overflow guards must be stated and justified.

5. **Church compilation and bounded internal soundness.** For each grade,
   construct the native encodings and programs, prove exact typing, computation
   and extraction, and connect them to an independently defined certificate
   checker. Internalize soundness for all inhabitants allowed by the encoded
   domain, not just generated canonical codes. Prove Void exclusion without
   assuming the internal consistency result. Verify the specified construction
   and object-level derivations in MM0, rather than merely declaring their
   conclusions as axioms.

6. **Indexed interpretation, folds and CPS.** Reuse the natural/source syntax
   contract for quotation and source folds, and the bounded interfaces for
   evaluation when needed. Specify the CPS answer type, translation, rank/size
   changes and substitution/computation laws. Implement it as a genuinely
   different fold algebra with original typing and semantic correctness.
   This branch may proceed alongside (4)–(5) after its source interface is fixed.

7. **Uniform internal consistency bridge.** Relate every accepted original
   contradiction certificate to a covered bounded model internally. Supply
   resource selection/coverage, proof-predicate adequacy and the exact
   all-budget quantification or restricted-domain transfer. Audit the
   applicability of incompleteness hypotheses to the chosen sentence. A family
   of external fixed-bound proofs, or MM0 checking such proofs externally,
   does not itself yield an original PTS inhabitant of that consistency type.
   Retain this as a separate final goal until all bridges are constructed.

## Current results and remaining programme

All three principal interfaces now have concrete checked realizations. The
782-module fresh safe check of 29 October 2026 preserves the earlier goals 1–2
baseline. The
[evidence ledger](EVIDENCE.md) records exact commands, hashes and limitations.

- [PTSNatural](agda/PTSNatural.agda) and
  [its adequacy interface](agda/PTSNaturalAdequacy.agda) provide original
  six-rule quotation, a faithful displayed correspondence for all four
  dependent Strong sorts, and ranked Church certificates with lawful typed
  handlers. Native equation elimination constructs ranked equality and
  dependent transport under the motive's equation specification. Arbitrary
  native Church no-junk and automatic fold-history independence are not claimed.
- [PTSNormal](agda/PTSNormal.agda) uses independently generated normal
  deductions and direct hereditary operations. Whole values and normalized
  type indices compute without proof-history obstruction; original soundness,
  completeness and termination are checked separately. The
  [fixed-program obstruction](agda/PTSNormalObstruction.agda) uses actual native
  readout and retains the external language lower bound and machine simulation.
- Goal4's closed original/Hilbert correspondence is complete. Agda proves
  literal66/compact61 soundness and completeness at the exact annotated subject
  and classifier, with derivability understood as propositional existence.
  Independently, MM0's `mm0OriginalReferenceExact` and
  `mm0OriginalCompactExact` prove original closed typing iff literal55/52
  derivability. Accepted slice44 covers 228 module pairs and 2912 public
  theorems with exactly the inherited PA26 foundation.
  [MM0 acceptance](../../docs/direct-r-handoff/verification/combinatory-deduction-2026-10-29/mm0/SOURCE-SLICE44.txt).
  The separate eight-module Rocq bridge identifies the literal numerical
  typing trace with original native typing and reconstructs arbitrary accepted
  judgments. Its fresh kernel/pristine acceptance covers 295 declarations.
  [Native arithmetic acceptance](../../docs/direct-r-handoff/verification/combinatory-deduction-2026-10-29/arithmetic-acceptance/RESULT.txt).
  These are separately checked foundations, not a verified MM0 parser or
  cross-kernel proof import. No unrestricted open-context completeness or
  untruncated Agda extractor is asserted.
- [PTSFragments](agda/PTSFragments.agda) now supplies goal3's cumulative
  restrictions of the actual direct normal model. Unary payload and telescope
  grades bound all annotation children and numeric fields, with a proved
  `g+2` derived-rank ceiling. Exact finite ordinals cover all four sorts,
  including empty fibres. Coherent inclusions and all-input coverage preserve
  original data; the application grade depends only on input grades and bounds
  the normalized subject and dependent classifier. Native finite programs
  implement application/inclusions, with separate actual typed extraction
  into each represented fibre. Whole-value history regressions remain `refl`.
  The fresh782 acceptance and independent reviews are recorded in the evidence
  ledger; fixed-grade families are not an all-grade internal evaluator.
- Goal 5 has completed its quantitative and native resource-interface
  components. The source producer's recorded resources have bound
  `tower(256*(N+1)^3+18,2)` in original serialized size N; native auxiliary
  construction adds fixed height. Restriction retains its ambient tower.
  A continuation `forall x. Gen(x) -> P(x) -> R` carries generation and U4
  validity through the existing iterator, with exact standard execution
  counts. One-step rules for the full source checker, native admission and
  the exact target comparison remain open; see the [current route](../../docs/direct-r-handoff/verification/combinatory-goal5-continuation-resource-2026-11-12/NEXT.md).
  Goal 6 remains a separate interpretation/fold development.
- Small public interfaces share large proof libraries: natural adequacy has
  499 project dependencies including itself and 54,822 physical lines at its
  recorded checkpoint. This is not a minimality claim.

## Historical component checkpoints

The snapshots below explain how the current interfaces were built. Their old
unfinished-status statements and module counts do not override the current
results above or the live evidence ledger.

- At an early checkpoint, the 65-shape Hilbert catalogue, native
  soundness/extraction and literal MM0 specification existed; original-typing
  completeness and the final MM0 correspondence were then pending. The closed
  goal4 correspondence is now accepted as recorded above.
- The QIIRT source and its canonical S annotation guards are safely checked.
  [CombinatoryApplication.agda](agda/CombinatoryApplication.agda) derives the
  canonical substituted application certificate, its naturality guard and
  term/type functor laws from the existing equations.
  [CombinatoryLogical.agda](agda/CombinatoryLogical.agda) now derives canonical
  K/P application and beta guards from ordinary typing.
  [CombinatorySLogical.agda](agda/CombinatorySLogical.agda) derives the
  dependent S codomain square, all six application guards and typed beta
  equality for arbitrary substitutions into its universal telescope.
  Arbitrary certificate coherence in the abstract syntax remains open.
- [NativeCombinators.agda](agda/NativeCombinators.agda) supplies the exact
  original dependent S/K/P templates, their typing/sorting ranks, normality,
  saturated beta laws and all seven native S telescope guards. The literal
  QIIRT recursor respecting every constructor/path, equality correspondence
  and dependent combinatory completeness remain open.
- Normal families, comprehension, products, computed types and raw original
  checking are checked. [NormalizedContextAdequacy.agda](agda/NormalizedContextAdequacy.agda)
  adds injective decoding, context sethood and exact normal-context
  correspondence. Every well-formed native context normalizes with original
  typing preserved and reflected, and with isomorphic normal typed fibres.
  The normalizer still retains native binders; this is not the direct
  binder-free evaluator or the full definitional-equality contract of
  deliverable 2.
- [NormalizedNaturalModel.agda](agda/NormalizedNaturalModel.agda) assembles
  the common categorical substitution direction, computed rank-and-type
  fibres, substitution laws and dependent normalizing application. It supplies
  a semantic interface for the next interpretation step, not that recursor or
  a new simultaneous normal-syntax/evaluation IIRT.
- [NormalizedModelComprehension.agda](agda/NormalizedModelComprehension.agda)
  supplies guarded comprehension with derived rank/type guards and beta/eta
  laws. [NormalizedModelAtoms.agda](agda/NormalizedModelAtoms.agda) puts the
  exact native S/K/P values in its typed fibres and proves naturality.
  [NormalizedModelCoherence.agda](agda/NormalizedModelCoherence.agda) proves
  dependent normal-product injectivity, including both component ranks, and
  semantic Ap proof irrelevance with output/type independence and native
  typing/beta soundness. Semantic injectivity is not abstract-QIIRT injectivity.
  [NormalizedModelAtomTypes.agda](agda/NormalizedModelAtomTypes.agda) identifies
  the literal K/P classifiers, including `fstS id` weakening, with their native
  types and transports the atoms into those exact fibres. The corresponding
  S comparison remains open.
- [NormalizedModelLogical.agda](agda/NormalizedModelLogical.agda) proves
  universe/decoding/product/application substitution laws, including arbitrary
  valid application certificates and their computed rank-and-type outputs.
  [NormalizedModelLifting.agda](agda/NormalizedModelLifting.agda) identifies
  native lift with pairing of projection-composition and the last variable,
  for arbitrary valid guards, including product naturality with that pairing.
  [NormalizedModelLiteralLifting.agda](agda/NormalizedModelLiteralLifting.agda)
  adds composition with literal `fstS id` versus projection over the extension
  by the substituted family, plus arbitrary-guard pairing congruence, guard
  transport and product-reindexing congruence.
  [NormalizedModelLiftLaw.agda](agda/NormalizedModelLiftLaw.agda) completes
  the exact literal `fstS id` lift-as-pair and product-substitution laws,
  both for arbitrary valid typing guards.
  [CombinatoryTransport.agda](agda/CombinatoryTransport.agda)
  supplies dependent annotation congruence and finite application-spine
  reindexing in the source, without assuming source product injectivity.
- [NormalizedModelApplication.agda](agda/NormalizedModelApplication.agda)
  proves that the dependent result type is substitution by the literal
  identity/argument pair, for arbitrary valid primitive guards. Application
  has the exact QIIRT point signature and proved computed-type compatibility;
  this is not yet a recursor from the literal source.
- [NormalizedModelBeta.agda](agda/NormalizedModelBeta.agda) derives application
  certificates from original typing, and evaluates typed application trees
  with semantic leaves via `runAp`. It proves original typing, witness
  independence, beta invariance and arbitrary-certificate K/S equations.
  P evaluates and decodes to the product of the domain and normalized opened
  family.
  [NormalizedModelProduct.agda](agda/NormalizedModelProduct.agda) derives the
  first-result classifier and family-argument guard from arbitrary valid
  two-step applications of the literal weakened P. It also identifies
  literal weakening with shifted native subject code.
  [NormalizedModelProductLaw.agda](agda/NormalizedModelProductLaw.agda)
  constructs the opened-family application certificate and result guards,
  and proves the exact literal `ElApp`/`Pi` beta-P equation for arbitrary
  valid certificates and guards, without assuming the target equality.
- [IdentitySubstitutionInterpretation.agda](agda/IdentitySubstitutionInterpretation.agda)
  gives a termination-checked displayed interpretation of the minimal
  universe/decoding signature with identity-substitution point constructors.
  Graph totality and functionality are proved; computed-type compatibility
  is extracted afterwards. Every operation is instantiated by the native
  normal model, not an assumed interpretation.
  [IdentityQuotientInterpretation.agda](agda/IdentityQuotientInterpretation.agda)
  adds genuine identity paths and set truncation, proposition-valued type
  graphs, structurally constructed contractible total fibres and native
  operation/path coherence.
  [UniverseQuotientInterpretation.agda](agda/UniverseQuotientInterpretation.agda)
  includes the genuine decoding--universe quotient path `El-univ`, with
  structural graph totality/functionality, computed-type preservation and
  native path coherence (`El-univ-coherence` is `refl`).
  [DisplayedImages.agda](agda/DisplayedImages.agda) and
  [ContextualGraphInterpretation.agda](agda/ContextualGraphInterpretation.agda)
  provide a termination-checked mutual interpreter of independently generated
  dependent contexts and general substitutions, with graph-derived pairing
  and decoding guards. Relational images avoid recursion on synthesized
  source types. [ContextualGraphExamples.agda](agda/ContextualGraphExamples.agda)
  tests actual nonidentity substitution and dependent native type codes by
  reflexivity. Exact ranked computed-type preservation is derived; type
  substitution preservation is `refl`. The contextual source includes U-sub,
  terminality, the substitution category laws, both projection beta laws,
  type and term identity/composition, unguarded universe substitution,
  pair reconstruction/composition, El-univ, El-sub and set truncation.
  A recursively computed semantic classifier relation has separately proved
  source coherence and native membership, avoiding synthesized-type recursion.
  Abstract composition and type/term reindexing with ordinary target laws
  are concretely instantiated by native normalized substitutions. Type
  reindexing also carries native agreement; generic term action need not be
  native, although the actual instance is literally so. The original `ty-comp` equation
  has no extra guard; graph totality and exact typing remain derived.
  Second-projection beta preserves arbitrary source
  guards, with the usual guard derived from first-projection beta.
  These structural/action/decoding paths are integrated.
  The current contextual fragment also interprets literal Pi-sub and guarded
  application, retaining all earlier computation observations. The full
  Combinatory source still requires atoms, application naturality and logical
  quotient paths. The public native API is retained; generalized graph helpers
  move to NominalContextualApplication.ModelInterpret and WithApplication.
  [NormalizedModelClassifierCodes.agda](agda/NormalizedModelClassifierCodes.agda)
  derives the first S telescope guard and literal arbitrary-guard lifting
  code laws. [NormalizedModelNormalApplication.agda](agda/NormalizedModelNormalApplication.agda)
  constructs already-normal applications from original typing and proves
  equality with native application and its classifier/decoding. The complete
  native S classifier comparison is now proved by
  [NativeSClassifier.agda](agda/NativeSClassifier.agda), including all seven
  guards and whole-type equality for arbitrary valid guards.
- Finite carriers, graded application, contextual certificate soundness,
  guarded fixed-domain models and Church table compilation provide components
  for deliverables 3 and 5. They do not establish every promised internal bridge.
- The [self-interpreter development](../self_interpreter/README.md) supplies
  folds, faithful source-compatible encodings and CPS components. Reconcile
  their typing/rank interfaces with the three presentations; do not assume
  a rank-only dependent algebra already exists.
- Exact check scope, commands, failed attempts and source hashes are in
  [the evidence ledger](EVIDENCE.md); its current checkpoint is authoritative.
  Fresh safe checking, copied-source stability and exact compiler failures
  are required for each accepted continuation.
  The264-module checkpoint passes fresh safe checking on26October2026,
  15:14:17–15:22:41UTC (504s), with no warnings. It includes the full typed
  source bracket compiler, hereditary totality under original typing and
  explicit annotation coherence, native finite atom/stage interfaces and
  target application naturality; see STATE.md for current boundaries.
- [AnnotatedCombinatorySource.agda](agda/AnnotatedCombinatorySource.agda)
  stores domain and family code children at applications. A genuine source
  I1/I6/I7/P3 extension has original native realizations and derived ordinary
  source application guards. [CombinatorySBracket.agda](agda/CombinatorySBracket.agda)
  constructs the five-argument S prefix from a source telescope substitution.
  The total annotated bracket builder and generated-spine reannotation have
  exact erasure and opening. General prefix realization now proves generated
  prefix annotations from independent typed inputs. The complete structural
  compiler proves source realization, the dependent product classifier and
  uniform beta from realized enriched open bodies. Original-PTS quotation
  and full native-source correspondence remain open. Raw-tree folds do not automatically
  descend through the existing quotient; dependent strong ξ/reconstruction
  equations and their adequacy must also be established without function eta.
- [DependentBracketImages.agda](agda/DependentBracketImages.agda) opens
  literal I/K/S images by parsing code and proves a strict body-size decrease.
  [DependentStrongImages.agda](agda/DependentStrongImages.agda) gives normal
  proof-side readback, forward soundness and the generated-redex rank drop;
  [DependentHereditaryMeasure.agda](agda/DependentHereditaryMeasure.agda)
  proves the local lexicographic decreases. These do not supply the missing
  general recursive step. [DependentNeutralSubstitution.agda](agda/DependentNeutralSubstitution.agda)
  constructs that step for neutral arguments, including original typing and
  forward reduction. The pure [hereditary operation](agda/CombinatoryHereditary.agda)
  reconstructs function/product images with checked parser contracts. Its
  totality proof discharges smaller-rank recursion from original typing;
  outer normalization additionally requires coherent metadata. Readbacks are
  canonical, while whole-record metadata reconstruction and the source-to-
  original-typing bridge remain open. Full annotation-size bounds and fresh
  family opening support the next metadata-aware worker.


Each milestone must record safe-check commands, exact public theorems,
remaining assumptions, concrete computation tests and the source/model/encoding
boundary. Consolidate experimental code only after the replacement meets the
same contracts. Existing historical evidence remains intact.

- [DependentStrongEquality.agda](agda/DependentStrongEquality.agda) defines
  equality by combinator computation, literal-image congruence, product-term
  congruence and replacement. It is native-beta sound on all runtime programs
  and complete on the existing Strong carrier. This repairs the equality
  boundary for those images without eta, while their general typed
  construction/normalization remains an independent obligation.
