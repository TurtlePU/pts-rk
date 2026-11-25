# Actual execution and its resource envelope

This gate follows the existing stage-indexed positive-certificate workers.
Application at successor stage calls lower-stage substitution; substitution
calls application at its own stage and otherwise follows the original finite
certificate. The instrumented versions return the same literal option result,
including failure. They neither consult the source checker nor assume typing,
successful execution, output checking or the desired consistency theorem.

Every main-call frame stores its kind, stage, cutoff, scope, original term and
certificate, replacement/argument term and certificate, and optional output.
Expansion frames also store the actual optional weak-head target. Children
use a declared eager left-to-right sibling order. The separate primitive
charge covers the specified constructor/word operations for annotated
substitution, renaming/lifting and target computation; variable-cutoff scanning
uses a conservative allowance. This is not a model of Rocq execution time.

The scalar resource is the sum of main-call count, primitive charges, serialized
field volume and optional output-certificate size. Counting the output both
in its frame and separately simplifies composition and gives a conservative
bound. The history codec has a proved decoder roundtrip and is injective.
Writing C for main calls, F for the number of fields and V for field volume,
its exact size satisfies `1 + |encode(history)| = 6*C + F + V`, with `F <= V`.
Thus encoded history size is strictly less than six times the scalar resource.
This concerns data size; serializing those fields is not charged as runtime.

The primitive envelope is `P(s) = 16*(s+1)^5`. The input cap s bounds stage,
cutoff, scope, both original term sizes, and both serialized certificate sizes,
and is at least one. Original term size counts numerical labels by value;
serialized term size is at most three times that measure. Consequently this
is not yet a bound polynomial in the binary input length.

The numerical recurrences inspect only numbers. Given an application bound A,
put `F_A(x) = P(P(x) + A(P(x)))`; the substitution budget is `F_A^(2*s)(s)`.
For a lower-stage substitution bound B and source-certificate size k, put
`pre = P^(2*k)(s)`; the precise application budget is
`P^(2*k)(pre + B(pre))`. In particular B occurs once, not once per expansion
node. Replacing k by s yields the uniform application budget. At stage zero,
application rejection is bounded by `P(P(s))`; recursion over stages supplies
the two budgets independently of any worker result. Monotonicity permits a
single explicit input cap, the sum of one and all seven numerical components.

The implementation is split so that the purely numerical recurrence is
checked independently of the actual worker-bound proofs. Generic callback
premises are numerical bounds for arbitrary inputs; the final joint stage
induction discharges them. They are not hypotheses assuming worker safety
or the consistency target. All eight modules pass
[fresh source-only acceptance](acceptance/final.json), exhaustive public
assumption reports, full recursive VM checking and fresh pristine comparison.
Focused feedback remains separate development evidence.

The resulting accounting does not yet bound the whole source producer's
recursion. Ordinary substitution frames do not materialize every transformed
subject, and no native Lift/Subst/checking witness is constructed or bounded
by these traces. Those indices and witnesses must be included before claiming
a complete native-history admission budget. Nor is the numerical recurrence
identified with the requested tower cut: it may need a sharper bound on
accepted originally typed sources, reusing the existing rank-compression
theorems. Native arithmetic representability, closure/initial-segment laws,
the independent D and K(C), source admission and the exact consistency/MM0
construction remain open. See [the revised roadmap](ROADMAP.md).
