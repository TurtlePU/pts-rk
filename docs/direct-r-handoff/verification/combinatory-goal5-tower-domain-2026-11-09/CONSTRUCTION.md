# Supplied-tower domain: external specification

`PositiveNormalizationTowerDomain.v` specifies a candidate independently of
source acceptance and rejection. `trace h B xs` retains the complete sequence
starting at 2, with h successive exponentiations and endpoint B. Its length is
h+1, and its endpoint agrees with the existing numerical `tower h 2`.

`restrict_trace` extracts an actual prefix at any smaller height, retaining
its endpoint bound. `trace_resource` transfers a bound at any height at most
p/2 to a supplied trace's endpoint. These operations use the supplied witness;
no normalized output is a domain field.

The external candidate is `admitted p := exists B xs, trace (p/2) B xs`.
Every standard p is admitted, and the predicate is downward closed. In native
natural-number metatheory this predicate holds everywhere because variable-height
towers are total there. That fact does not supply an internal tower-totality
proof, a proper nonstandard cut, or closure proofs in the interpreted calculus.
The corresponding PTS predicate and K(C) remain to be constructed.

Next implement the trace's annotated native constructors and its prefix fold,
using independently chosen numeric codes. Derive native endpoint bounds from
that fold. Then define the actual PTS domain and exact restricted consistency
type, before native source soundness. Only the arithmetic closure laws used by
that construction should be claimed; a fixed finite resource interval cannot
be successor closed.

This is an external interface milestone within the remaining domain/native
soundness stage. It does not finish that stage or goal 5. The accepted
quantitative step 1 and its immutable archive remain historical evidence.
