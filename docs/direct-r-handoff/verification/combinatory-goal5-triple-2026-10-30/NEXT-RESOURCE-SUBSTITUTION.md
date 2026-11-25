# Next gate: substitution with explicit occurrence order and outcomes

The external specification gate below is now completed beyond the fixed-head
case: general occurrence substitution and accepted root/weak-head preservation
have [fresh acceptance](../combinatory-goal5-substitution-2026-11-04/general-acceptance/final.json).
Additional checked counterexamples rule out unrestricted rejection preservation
and literal classifier preservation beneath arbitrary binders. The live next
task is the [native operational contract](../combinatory-goal5-substitution-2026-11-04/NEXT-NATIVE-SUBSTITUTION.md).
The following October plan is retained as provenance; its universal checker
correspondence proposal must be read with those later boundaries.

This contract follows the finite native three-occurrence binder construction.
Its fresh acceptance was pending when this plan was written; the replacement
[full audit](recovery-2026-11-04/acceptance/final.json) and additive
[release gate](recovery-2026-11-04/release-gates/release.json) passed5 November.
The finite frame constructs both literal endpoint graphs from independent
child/lifting, context and comparison witnesses. It is not a general
same-context substitution theorem or arbitrary native graph inversion.

## Two checked boundaries for the generalization

[`ResourceSubstitutionOrder`](../../../../theories/self_consistency/ResourceSubstitutionOrder.v)
uses the original annotated step `(λx. x k) u → u k`, with `k = var0` and
`u = var1`. For `F = [A] ⇒ B`, the exact source analysis has context
`[(0,A); (1,F)]`, while the target has `[(1,F); (0,A)]`. The contexts are
distinct and externally proved permutations. Both actual checkers accept when
A and B are ground. No target analysis exists at the source's literal ordered
context. This refutes a universal same-context interface for these proof codes;
it does not supply a native exchange theorem or refute a provenance-sensitive
substitution construction.

[`ResourceSubstitutionFailure`](../../../../theories/self_consistency/ResourceSubstitutionFailure.v)
uses the same original step but assigns ground type to the argument candidate
where the source expects an arrow. The source has a positive Analysis with a
false residual; the target candidate fails structurally and has no Analysis.
Both complete checkers reject. Thus preservation of the rejected checker answer
must not be strengthened to preservation of positive graph existence or
structural-failure equivalence. The finite three-occurrence theorem has stronger
properties because of its particular source/proof shape.

## First implementation gate

Specify and check the external occurrence-sensitive substitution operation
before committing to its native graph. Its smallest useful test must include
the variable in function position above, in addition to the completed free-head
argument-position tests. Retain distinct occurrence slots even for equal proof
codes, literal source annotations, original binder cutoffs, and ordered context
construction.

1. Track how the argument-analysis stream is split and interleaved with the
   body's free occurrences. Source and target context codes are separate
   indices related by an explicit operation; do not silently exchange them or
   replace the ordered lists by sets.
2. State the outcome interface explicitly. A result covering every candidate
   needs structural rejection as well as a positive graph with a possibly false
   residual. An alternative may first handle independently justified compatible
   shapes, but must prove the required accepted-case coverage rather than assume
   the desired target graph. These are alternatives to evaluate, not completed
   native constructions.
3. Prove the exact original substitution and checker correspondence for that
   operation. Include the order-changing accepted case and the positive-false
   to structural-failure case. Keep failure and false-residual evidence distinct.
4. Internalize the independent operation at checked fixed ranks. Construct
   output generation/scope, endpoint graphs or negative outcomes, and validity
   transport. No output Analysis/Gen/Valid or desired equality may be an
   admission field. Standard realization must instantiate the actual complete
   native term and preserve its literal residual computation.

Only then extend the recursive driver to arbitrary occurrence lists, erasure,
application and binders, with iteration and reentry. Binder substitution must
transform annotations even where no resource analysis of an erased argument is
needed. The existing lifting and empty-arrow modules provide checked operations;
they do not supply arbitrary substitution, native failure outcomes, or a
Gen-to-analysis producer. Check the complete new types rather than assuming the
finite frame's rank15 remains the bound for recursive operations.

Original-PTS adequacy, type-sensitive Bottom separation, uniform internal
certificate soundness, and the exact inhabitant of `J(NAT(C))` remain subsequent
mathematical obligations. These two boundary results refine the proposed route;
they are not impossibility results for internal consistency.
