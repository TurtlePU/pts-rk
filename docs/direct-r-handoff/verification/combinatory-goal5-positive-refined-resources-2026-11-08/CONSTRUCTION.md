# Returned certificate bounds and actual formation grades

This gate refines the data passed between the existing positive-normalization
workers. It leaves their programs, original typing, source admission and all
previously accepted proof files unchanged.

Write `size(d) = |d| = code_size (encodeN d)`, with analogous encodings for atomic
and step certificates. Failure has result size zero. The following bounds
hold on raw inputs, independently of typing or successful checking:

| Worker | Returned certificate bound | Main-call bound |
| --- | --- | --- |
| Substitution at stage 0 | `size(d) * size(du)` | `size(d)` |
| Application at stage 1 | `4 * size(d) * size(du)` | `size(d)` |
| Substitution at stage 1 | `(4 * size(du))^size(d)` | `(4 * size(du))^size(d)` |
| Application at stage 2 | `(4 * size(du))^size(d)` | `(4 * size(du))^size(d)` |

The first two returned-data bounds were previously accepted. The other bounds
are new. Both substitution rows cover all three mutually recursive families.

`PositiveNormalizationSubstitutionOutput.substitution_bilinear_callback`
proves the simultaneous substitution bound from the explicit callback law
`|out| <= 4*|head|*|argument|`. The existing stage-one application theorem
discharges that law. Its inputs are returned certificates, never accumulated
child-history resources. Binder cutoffs remain arbitrary, and malformed inputs
and `None` branches are retained. `PositiveNormalizationApplicationOutput`
uses the new substitution theorem once at a lambda; expansion only rewraps
the stored witnesses along the existing application spine.

`PositiveNormalizationCallBounds` separately counts the actual instrumented
calls. At stage zero, certificate constructors pay for their structural child
calls and for the rejecting application callback. Stage-one application visits
one expansion spine and at most one stage-zero substitution. Stage-one
substitution bounds an application callback by its actual returned head
certificate, using the new output bound; child call totals are only added.
The declared eager sibling order and failed outcomes remain covered.

`PositiveNormalizationStageStability.workers_stage_stable` proves that a
successful result at stage `r` is the exact result at every `q >= r`. This
asserts neither persistence of failure nor equality of whole histories.
Its generic callback refinement covers all nine certificate constructors.

`PositiveNormalizationStageWork` strengthens the comparison for actual
instrumented workers: successful runs have exactly the same recorded tree
after deleting only the first, numerical stage field of every worker frame.
All other inputs, outputs, actual target fields and child order are preserved.
Declared primitive charges are equal, and equality of main-call counts follows
from equality of those trees. The original field volume and peak may differ
because numerical stage labels remain in the actual trace. The comparison
therefore does not discard their eventual resource obligation.

`PositiveNormalizationFormationBounds` combines that raw stability with the
existing success theorem for original typing and independently accepted input
certificates. Application at an original product-formation grade `r` equals
application at any larger executable allowance. Substitution has the analogous
equality at the original formation grade of the declaration being replaced.
The source producer's actual `formation_budget` is covered by its existing
soundness theorem. The program continues to use that computable budget; no
typing proof is extracted into it. The four low-grade bounds consequently
apply even when that program's allowance is much larger.
The same typing premises derive the stronger instrumented-run agreement,
including the exact worker called by the unchanged source producer.
The four main-call estimates therefore transfer to excess allowances as well.

The result-size bounds count the existing serialized certificate tree, not
annotated subjects, native witnesses, bit operations or execution time. They
do not supply the joint profile needed for the independent arithmetic domain.
The earlier all-input source envelope remains valid and too coarse for the
intended tower argument. Neither its excess growth nor a loose iteration of
these new bounds is a lower bound on actual execution.

[Fresh acceptance](acceptance/final.json) passes all 60 public declarations
(166 closed reports), with 57 exact sources/58 objects, full recursive VM
checking and an exact fresh-pristine assumption inventory. All 2373 prior
proofs are preserved. This is dependency-closure acceptance, not full repository
CI. [Commands](COMMANDS.md) retain the exact results and all focused attempts.
The TeX/PDF remains unchanged. See the [independent review](REVIEW.md) and
[remaining steps](NEXT.md) for the next joint quantitative obligation.
Goal 4 remains complete; goal 5 is open.
