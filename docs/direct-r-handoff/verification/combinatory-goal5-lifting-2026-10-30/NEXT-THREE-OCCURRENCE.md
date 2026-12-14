# Next gate: native three-occurrence binder transport

The 22 lifting/wrapper modules passed focused checks and fresh acceptance: all 527 explicit declarations are closed, full recursive VM checking passes, and the complete assumption inventory equals pristine upstream. See [accepted evidence](COMMANDS.md). This is the next implementation contract, not a claim that the native assembly already exists. It supersedes the missing-lifting portions of the earlier three-occurrence design.

## Reuse the checked interfaces

- `ResourceAnalysisLiftEndpoints.endpoint target arguments`, with `endpoint_typed` and `endpoint_type_sorted`, consumes selected + the eight lifting indices + their driver. `target=false/true` constructs the source/target old Analysis graph; `arguments=true` selects Arguments. The complete function type is in `U15`.
- `ResourceAnalysisLiftGeneration.generation arguments output`, typed at `ResourceAnalysisLiftGenerationCore.generation_type arguments output : U15`, derives C1 Gen4 for either literal source endpoint from the same driver. No endpoint generation is an admission field.
- `ResourceAnalysisLiftRealization.standard_analysis_realization` covers both external families with one shared residual program and exact evaluation agreement. Its `original_analysis_realization`/`original_arguments_realization` specialize to original `Context.wr`; raw coverage reconstructs accepted outputs and distinguishes structural rejection. This is standard coverage, not arbitrary native graph inversion.
- `ResourceComparisonArrow.wrap_trace` wraps any actual child trace into the literal empty-arrow operands. `ResourceComparisonArrowValidity.guard`, `forward`, and `reverse` derive canonicality and both Holds maps; their complete types are in `U9`. The Boolean remains the actual two fixed head tests AND the child Boolean. Only `ResourceComparisonArrowRealization.standard_comparator_agreement` identifies the standard quoted result with the comparison compiler.

## Exact next theorem

For `j : Fin n` and original annotated `ann,u : Term nat n`, retain

```
body = ((var(fsucc j) var0) (lam var0 var1)) var0
input  = app (lam ann body) u
output = ((var j u) (lam u (shift u))) u.
```

`ResourceAnalysisBinderBeta.substitution_exact` and `original_beta` already prove the original annotated equation/step. There are three resource occurrences but four syntactic replacement sites: the inner annotation becomes `u`, and its body becomes original `shift u`. The outer annotation `ann` remains literal in the input and disappears with the outer beta redex. Native assembly must use these literal indices, with its middle target `u'` supplied by a cutoff-zero lifting driver.

Put `L(B)=arrow nil B` and `F=[A]⇒([L(B)]⇒([C]⇒R))`. Use exactly `ResourceAnalysisTripleBeta.input_proof`, `output_proof`, `source_expression`, and `target_expression` as the standard specification. Construct native graphs for both endpoints at common selected/context/type indices, retaining each endpoint's literal source/proof/residual indices, then typed maps

```
Valid(Pin) -> Valid(Pout)       Valid(Pout) -> Valid(Pin).
```

Use the same existing rank-1 validity predicate. Pin/Pout are actual native residual programs, not Boolean answers substituted by the metatheory. Their standard evaluations must agree with the two specified expressions, including rejecting cases.

## Independent inputs and the remaining context obligation

Supply actual first/third child analyses of the same `u`, plus a middle `AnalysisLift(selected,0,u,u',d2,G2,upG2,T2,p2)`. The checked endpoint and generation consumers supply both middle analyses and both generations; retain three distinct occurrence slots even when proof codes coincide. Supply the ordinary raw numeral/source guards, actual comparisons `(T1,A)`, `(T2,B)`, `(T3,C)`, and independent diagonal evidence for A/B/C. Derive self-traces/truth from that evidence; wrap the B diagonal and middle comparison using the checked Arrow operations. Neither output Analysis, output Gen nor output Valid may be an input.

**The lifting endpoints alone do not give `Bound(upG2,nil)` or `Outer(upG2,G2)`.** Construct these native context-operation witnesses from a suitable independent cutoff-zero context traversal, or expose genuine operation certificates explicitly in the finite assembler. Do not infer them merely from a lifting inhabitant. For standard quotations, `ResourceAnalysisShift.shift_context_zero_bound/outer` and the existing context-operation realization give these exact witnesses; this does not automatically establish the arbitrary-native context law.

Preserve ordered multiplicity. The source uses `Append(G2,G3,H23)` then `Append(G1,H23,H)`; the target uses `Append(G1,G2,H12)` then `Append(H12,G3,H)`. Construct unit/head-prefix instances and connect both parenthesizations at the same H using actual ordered Append laws/evidence. No exchange or deduplication is allowed.

## Completion criterion

The remaining work is the finite native three-occurrence assembler, its graph-derived guards, both low-validity maps, and a standard adapter with exact residual correspondence. Reverse validity must recover A/B/C checks from the head F check and restore diagonal conjuncts through proved truth/wrapper maps. It must not assume acceptance of any child or identify an arbitrary Trace with the compiler.

The external `ResourceAnalysisTripleBeta` already proves endpoint analyses, fixed-spine component recovery, expression transport, failure agreement, and full checker agreement. Those propositions do not supply the native assembler. Check the new complete term ranks directly rather than reusing U15 as an unproved bound for the whole interface. General resource substitution, arbitrary native inversion, original-PTS resource adequacy, and internal consistency remain later gates.
