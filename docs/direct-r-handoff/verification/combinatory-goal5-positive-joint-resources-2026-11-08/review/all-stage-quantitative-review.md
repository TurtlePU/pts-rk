# All-stage quantitative route: read-only review

This is a mathematical design review, not a proved all-stage bound or an acceptance claim. It inspected the actual worker definitions and original typing lemmas. No proof source, Dune file or accepted archive was edited; no compiler was launched.

The affordable route must retain **three distinct quantities**: the selected variable/function classifier grade, an ambient bound on redexes and annotations, and a resource profile distinguishing future callable behavior from already stored expansion evidence. Replacing all three with total certificate size is precisely what loses the intended elementary bound.

## Exact facts already available

`PositiveNormalizationStratified.NormalSpec` bounds the formation grade of the *replaced declaration*, not the grade of every subterm or of the final subject. `AtomicSpec` adds the crucial fact for an `inr q` result: the original subject's classifier has formation grade at most the substitution bound. A neutral `inl` result does not need that restriction. `StepSpec` preserves accepted weak-head evidence. These distinctions are present in the checked correctness induction and should remain in its quantitative strengthening.

`selected_classifier_grade` derives the initial callable grade. `application_classifier_bound` carries it along a selected-head application spine. `lambda_inputs_bounded` lowers the substituted domain grade strictly when entering a lambda. The codomain grade may remain unchanged; following `NExpand` also preserves the classifier grade. An induction that lowers grade at every application or expansion is invalid.

The original normalization infrastructure supplies reusable, independent structural lemmas:

| Existing declaration | Legitimate use |
| --- | --- |
| `RedexRanks.product_rank_components` | Domain grade is strictly below product grade; codomain grade is only bounded above. |
| `application_argument_rank`, `application_result_rank` | Transport those facts through original typed applications. |
| `type_rank_substitution`, `type_rank_reduction`, `Morphisms.type_rank_replace` | Preserve classifier grades through literal operations and accepted witness targets. |
| `Safety.safe_replace`, `safe_substitution`, `redex_bound_substitution` | Bound residual redex ranks by `max d a`, using original typed substitution and all-occurrence input bounds. |
| `AutomaticBound.safe_syntax_bound` | Derive an ambient all-occurrence bound `1+d+N` from original typing, context literal/node caps and source syntax. |
| `conservative_rank_sound`, `conservative_rank_magnitude` | Closed-input specialization, with rank at most `2*encodingSize(t)+1`. |
| `Bounds.nodes_replace`, `nodes_subst`, `Runtime.*Costed_bound` | Charge actual annotated substitution/renaming and bound their data without postulating target success. |
| `FormationBounds.*formation_work`, `StageWork.workers_stage_work` | Transfer successful worker data, stage-erased history and primitive charge to the unchanged producer allowance, after success is derived. |
| `SourceCompression.compressed_source_input_bound` | Reuse the existing all-raw cubic cap `64*(N+1)^3` after complete-support compression; do not repeat label normalization. |

A final subject with classifier grade zero can still contain high-rank computations or annotation computations. Thus classifier grade does not replace `RedexBound` or `RankSafe`. A literal weak-head target preservation lemma for the latter should be derived from original subject reduction, product-rank inversion and `safe_substitution`; it is not already exported as an arbitrary-reduction theorem in these files. This provides provenance for transformed subjects, not a size bound by itself.

## Concrete stronger invariant to develop

Keep the actual `NormalSpec/AtomicSpec/StepSpec` typing/checking premises, and strengthen their conclusions by a resource *profile*, derived by their existing induction. Do not add the desired profile as a new source-admission hypothesis.

A profile needs a passive weight (annotation certificates and stored `W`/`NExpand` data), an active callable component, an independent subject/term-size cap, and a bound on local primitive work. The active component must retain its dependence on the argument's lower-grade profile rather than evaluate everything at the complete returned-certificate size.

The `NExpand w q` clause adds passive evidence and the actual witness-target charge, then delegates future calling to `q` at the same classifier grade. It must not increase the iteration hierarchy merely because `w` is large. The lambda clause delegates to substitution at the strictly smaller domain grade while retaining its body as callable structure. The `AtomicSpec` selected-head application case is where the lower-grade argument profile is applied. Unselected neutral construction only combines passive/tree weights. The `subW` clauses must still traverse and charge stored annotations/arguments; calling them passive does not erase their cost.

At the first grades the accepted bilinear application bound and exponential substitution bound instantiate this pattern. Above them a scalar certificate-size recurrence does not suffice: repeated application of a loose exponential callback estimate produces a tower whose height depends on an already expanded child size. A useful next interface is a typed, environment-indexed majorization relation with a *symbolic future-application component*. Its construction must be independent of evaluating the worker or its eventual run resource; the fundamental lemma must derive that relation from original six-rule admission. Same-grade codomain results require retaining the component through a whole application spine, not just a one-call size estimate. The current files do not contain this higher-order quantitative fundamental lemma.

For the whole producer, combine source children using the independently derived profiles before collapsing to a scalar. The literal producer receives original source subjects at each six-rule application; its computed formation allowance is unchanged. Derive lower-grade success from original typing, use StageWork/FormationBounds to transfer the measured work, then separately count the stored stage fields. A final scalar envelope should be collapsed only after this typed source induction and the existing compressed-input bound.

## Why the existing TOWER theorem is not a shortcut

`BoundedNormalization.fixed_rank_normalization` proves the cost of `normalizeCosted`, the bottom-up greedy reducer, at `tower(2*d+1)(nodes(t)+5*d+2)`. `Normalization.normalization_in_TOWER` supplies the corresponding automatic bound. Neither theorem bounds the current certificate producer, its repeated witness-target traversals, its retained derivation history, or arbitrary reduction sequences. Equality of normal forms does not bound the size of these intermediate histories.

Reusing either cost theorem therefore requires a new explicit simulation or weighted residual/potential theorem for the unchanged workers. Merely applying normalization existence, confluence or final-normal-form size is insufficient. The grade and local operation lemmas above can be reused immediately without invoking this final normalization theorem or assuming the desired resource bound.

## Completion boundary

There is a credible structural route, but no established all-stage fixed-rank elementary bound for these exact workers follows from the inspected sources. A target of tower height polynomial in compressed source size remains a proof obligation, not a consequence of the current stage-two estimates. The lower bound on the older numerical envelope concerns that envelope only and proves no worker lower bound or impossibility.

Full step 1 also needs the actual transformed-subject bounds and the sizes of the particular native checking/lifting/substitution witnesses. Stage-zero native witness constructors are concrete and can be measured now; an all-stage witness bound must refer to an actual defined witness construction or a separately proved compositional interface. Bounds on external call histories alone do not finish that obligation. The final comparison must identify the supplied tower's height and input parameters explicitly. No independent domain, native admission, machine/bit runtime or internal consistency claim is made by this review.
