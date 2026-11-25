# Remaining work after stage-zero substitution safety

The stage-zero component passes [fresh acceptance](acceptance/final.json),
including complete recursive checking and exact pristine assumption agreement.
Goal 4 remains complete; goal 5 remains open.

1. **Complete the native execution interface across stages.** Stage-zero
   substitution supplies the base case, including compatible binder lifting,
   literal term/certificate endpoints, source checking and low output safety.
   Extend one common history interface over application and successor-stage
   substitution. Cover neutral application, lambda return, function expansion
   and the normal-head callback of substitution, with honest failure outcomes.
   Derive checking and low preservation from the actual transition evidence;
   do not add output traces, output validity or whole successful histories to
   original source admission. Prove standard quotation/scope agreement and
   identify the resource measure for complete histories, not just certificates.
2. **Derive sufficient resources and source admission internally.** Internalize
   the existing original six-rule construction with annotations, dependent
   substitution and unchanged conversion behavior. Prove that its actual
   executions fit resources available on the intended finite-ordinal domain;
   the formation-stage bound and certificate-tree bounds are insufficient by
   themselves. Internalize evaluation and the type-sensitive Bottom separation.
   Pointwise external construction of closed native witnesses does not give a
   uniform native producer or an admission bridge from rank-four generation.
3. **Close the exact consistency interface.** Prove the needed one-way internal
   comparison for the intended typed-equality trace predicate, discharge the
   resource/domain guards, and transport the exact sentence to a closed
   `J(NAT(C))` inhabitant. External raw-Bottom rejection remains a separate fact.

## Next exact gate

Build the application transition layer as a reusable interface to lower-stage
substitution, then use it for the normal-head application branch of successor
substitution. Aim for the common arbitrary-stage history and safety theorem,
using the completed stage-zero component as the base, rather than duplicating
a separate ad hoc stage-one development.

`app_with` has three cases: a neutral application certificate; a literal
lambda return `NExpand (WBeta da du) q`; and a function expansion
`NExpand (WFunction w) d`. Its lambda branch uses substitution at the lower
stage, while the expansion branch recurses on the function certificate. The
higher substitution worker may now successfully return a normal certificate
from its atomic application branch. These transitions must retain the same
literal substituted terms, replacement certificate, target square and Boolean
answers already handled by the stage-zero interface.

An application worker's successful return alone does not certify its input
function or argument: its neutral branch returns immediately. Keep their
checking data explicit and derive output checking and low truth from them.
The standard realization theorem must likewise require independent function
and argument traces for application, and replacement traces for substitution;
it cannot cover every raw successful application without those inputs.
Use one five-family mutual successful-history graph, adding application to
the four substitution families. Erase stage only for safety; exact external
failure agreement must retain the stage. Recursive application/substitution
fields then become motives, avoiding nested rank-18 history guards.

Extend the shared-algebra package to retain separate function, argument and
output Boolean guards with the low implication. Guarding only the conjunction
of the two inputs loses component canonicality needed by expansion. A flat
three-guard package appears to retain fibre U4; this is an unverified design.
Use separate opened-algebra endpoint folds and explicit independent input
traces, then check the actual new motive/fibre ranks. The old ranks do not
transfer automatically. Preserve literal Boolean conjunction expressions: identifying
`And b true` with an arbitrary `b` would require unavailable eta conversion.
Use the proved guarded truth laws instead.
Failure is an execution outcome, never an inference that checking is false.

Start from the actual worker definitions and the completed source interfaces:

```sh
sed -n '72,185p' theories/self_consistency/PositiveNormalizationStratified.v
cat theories/self_consistency/PositiveNormalizationNativeSubstitution.v \
    theories/self_consistency/PositiveNormalizationSubstitutionEndpoints.v \
    theories/self_consistency/PositiveNormalizationSubstitutionValidity.v \
    theories/self_consistency/PositiveNormalizationSubstitutionRealization.v
```

[Concrete proposed interface](NEXT-DESIGN.md) and
[independent design review](NEXT-DESIGN-REVIEW.md) record the next unimplemented
construction and its exact input premises.
