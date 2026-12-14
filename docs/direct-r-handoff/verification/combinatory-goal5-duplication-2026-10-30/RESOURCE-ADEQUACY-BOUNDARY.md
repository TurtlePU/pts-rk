# Original-PTS/resource adequacy boundary

Read-only source audit, 30 October 2026. No proof module, Dune input, or checker
was changed or run. The companion JSON records the inspected source hashes.
This is a planning result, not a new kernel-checked adequacy or counterexample
theorem. The frozen duplication acceptance remains separately owned.

## What the current theorem covers

`ResourceTyping.v:105–140` defines an independent occurrence-resource calculus
on original annotated terms. `infer_exact` (219) relates its checker to its own
`Derives`, not to `Typing.typ`. Resource contexts are ordered lists of
`(index, resource-type)` occurrences (80–94); resource types are ground or a
finite-list arrow (30–47). They are not original dependent declaration contexts
or original source types.

`ResourceTypingExpression.analyse` (56–71) and
`ResourceTypingAnalysis.Analysis` (15–33) preserve this exact scope. Successful
analysis can return a false residual. `ResourceAnalysisRealization` proves
standard/raw coverage and actual native residual evaluation (13, 47, 62),
including structural failure externally. `ResourceAnalysisValidityTypes:16–26`
and `ResourceAnalysisValidity.guard_typed` (163) derive canonical Boolean output
from a graph witness; they do not turn that output into truth. Fixed duplication
and erasure transport this auxiliary acceptance. None establishes source-typing
admission or Bottom separation.

## Concrete obstructions to stronger readings

| Source fact | Consequence for an adequacy theorem |
|---|---|
| `ResourceTyping.infer:109` rejects every product; `Typing.typ_Π:28–31` forms dependent products. | Even originally typed products have no certificate in the unchanged resource calculus. A source interpretation needs a product clause or an explicitly justified translation. |
| `infer:107` accepts only `U selected`; `Ranks.RankSorts:6–9` gives every `U i : U 0`. | A fixed selected-sort checker does not admit all original sorts. Quantifying `selected` externally does not supply a uniform source invariant. |
| `infer:108` assigns any well-formed resource type to a variable; `Typing.typ_var:32–34` uses actual shifted declaration lookup. | Source/context and classifier compatibility must be separately defined and proved. |
| `infer:110–115` and `resource_lambda:131–133` ignore the annotation; `Typing.typ_λ:35–38` requires its sorting. | Raw generation/scope of the annotation does not supply its typing, semantic interpretation, or normalization. |
| `resource_application:134–136` returns a simple arrow codomain; `Typing.typ_app:39–42` returns dependent substitution. | General resource substitution is necessary operational work, but a source-classifier interpretation must also account for the actual `B[u]` endpoint. |
| There is no resource conversion rule; `Typing.typ_conv:43–46` uses scoped beta equality and a sorted target. | Conversion needs independent invariant transport, not an assumption that all equality intermediates normalize. |

**Surviving annotation example.** By unfolding the current checker, for every
`selected` and every closed annotation `ann`,

```
infer selected (lam ann (var fzero)) (rabs (rvar ground))
  = Some ([], arrow (rcons ground rnil) ground).
```

Take `ann = ResourceTypingBeta.omega` at scope zero. Its definitions
(`ResourceTypingBeta.v:156–157`) are the same closed terms as
`InvariantObstructions.delta/omega:82–84`. Existing checked declarations
`ApplicationInvariantPilot.omega_step_identity:64`,
`omega_reduction_identity:71`, and `omega_no_normal_reduct:77` establish that
Omega has no normal reduct, not merely that one infinite path exists.
Original `Reduction.step_lam_left:16–19` reduces annotations; the body `var 0`
has no step. Thus the accepted annotated identity has no full annotated normal
reduct. **This combined lambda conclusion is a mathematical consequence of the
inspected definitions and lemmas, not a newly compiled theorem.** It is not a
counterexample to originally typed normalization; no original typing of this
lambda is asserted.

**Erased argument example.** Existing `ResourceTypingBeta.erased_omega_accepted`
(164) and `omega_self_beta` (158), with `Reduction.step_app_right:28–31`, show why
acceptance cannot imply strong normalization. In contrast,
`erase_original_beta` (112) supplies the intended weak erasing step. A self-loop
alone does not rule out a normalizing alternative. The surviving-annotation
example above is the separate obstruction to full annotated normalizability.

## Minimum extension, conditional on the intended observation

Full strong normalization is **not** a prerequisite imposed by this audit.
If the eventual consistency argument needs only a weak-head observation, retain
the permissive erasure rule and prove an independent, source-indexed invariant
that implies precisely the required Bottom separation. Head normalization alone
does not supply that type-sensitive separation: it needs its own theorem.

If full annotated normal forms are required, add a separate stronger adequacy
layer for surviving annotations and product components. Preserve the current
auxiliary calculus and its intentional unchecked erasure behavior. The stronger
layer must be independently generated, with original context/classifier
compatibility, all-index sort admission, dependent application, and conversion
handlers. Its existence must be constructed from actual source derivations or
an independently justified source translation; it cannot be an assumed valid
model, a successful normalization transcript, or an appeal to the desired
internal soundness theorem. External source theorems do not themselves construct
the fixed-rank PTS inhabitant in `README.md:626–630`.

A useful subsequent source-adequacy pilot is one product, an annotated identity,
and dependent application under a represented declaration context, preserving
their exact source classifiers and one conversion endpoint. That exposes the
missing interpretation obligations before expanding a large source-rule fold.

## Keep the next substitution contract narrow

Prove the auxiliary resource substitution driver with a distinct argument
analysis for each demanded occurrence of the same source `u`, exact ordered
context routing, constructed result graph/scope, and an empty-list branch that
requires no resource derivation of `u`. For the proposed test with three
computational occurrences and another occurrence inside an annotation, the
current calculus demands **three**, not four, resource copies. Original syntax
substitution must still transform the annotation. That syntactic obligation is
not annotation adequacy; charging it an extra resource occurrence silently
changes the calculus. Any stronger annotation layer should be stated separately.

Conversion likewise must retain the independent source equality relation:
`InvariantObstructions.detour_equality_accepted:93`,
`detour_typing_accepted:98`, and `detour_middle_beta_loop:108` already demonstrate
accepted equality histories with divergent untyped intermediates. This is a
reason to design endpoint invariant transport, not an impossibility result for
the coded operational route.
