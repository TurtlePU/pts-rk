# Reassessment: keep the target, change the proof route

Stage 1 is still open. This reassessment removes two unnecessarily restrictive
requirements and proves the numerical replacement for one of them. It does
not declare the unfinished stage complete under a new name.

## The interpretation comparison is route-specific

The endpoint remains an actual original annotated term `c : J(NAT(C))`, for
the full independent explicit-equality source and `C = forall p,w. not A(p,w)`.
The [previous interpretation analysis](../combinatory-goal5-explicit-source-2026-11-13/INTERPRETATION.md)
correctly distinguishes the selected-model/Henkin construction from the native
resource carrier. It does not prove that the target is impossible.

The old continuation order made the native `K(C) -> J(NAT(C))` comparison an
entry requirement for every route. That is unnecessary for the arithmetic
route: first derive `EA |- C^(2S)`, then an H deduction of `NAT(C)`, and apply
the specified interpretation's deduction preservation. No identification of
its finite ordinals with native carrier indices occurs. The transfer used here
is [Pakhomov, Corollary 5.3](https://arxiv.org/pdf/1907.00877v2), for first-order
H and predicate-only Pi1 sentences.

This changes dependencies, not the final standard of evidence. A checked H
deduction and an implementation of the specified composite J are still
required to produce the literal PTS term. J remains the previously specified
H/R/WF composite, chosen independently of C; only its implementation is
deferred. The existing direct R-to-PTS interpretation is useful infrastructure,
not automatically the identical composite. Published existence results may
support an on-paper internal-consistency theorem, but cannot be inserted as new Rocq axioms or
reported as a checked term. The interpretation work moves to the transfer
stage; the native comparison disappears from this route altogether.

## Proof expansion need not inflate normalization height

Let `q` be a checked original closed certificate, `s` its measured source
input, and `m` an independent bound on its subject's `encodingSize`. The old
`closed_typed_source_resources` used one bound for both quantities. Feeding
an expanded compiler output size into that common bound could make the tower
height unnecessarily large.

The new [PositiveNormalizationSeparatedResources.v](../../../../theories/self_consistency/PositiveNormalizationSeparatedResources.v)
separates them. Its main theorem is:

```
check empty q = true
source_input empty q <= tower k m
encodingSize (subject q) <= m
------------------------------------------------------------
run_resource (produce_run empty q) <= tower (k + 4*m + 18) 2
encoded_history_size              <= tower (k + 4*m + 18) 2
```

This is about the existing producer. Source acceptance supplies successful
execution; the independent typed-subject theorem supplies its output cap.
Neither success nor a normal-form bound is added as an admission premise.
`source_output_shared_tower` absorbs both source-processing and output sizes
in the same tower; `closed_elementary_source_tower` composes that estimate
with the actual producer. [Verification](CHECKS.md).

For `m(L)=a*(L+1)^3+b`, the resulting height is
`(4*a)*(L+1)^3 + (k+4*b+18)`. The supplied-tower corollary proves the comparison
with `tower(floor(z/2),2)` when

```
L >= length_threshold (4*a) (k+4*b+18)
2^(L-1) <= z.
```

The small-length corollary supplies one fixed allowance below that threshold.
Here k,a,b must be fixed independently of L. An unspecified elementary bound
is not a discharged premise; the compiler still needs actual constants.

The theorem quantifies over k: it also permits
`k(L)=c*(L+1)^3+d`. Substituting gives height
`(c+4*a)*(L+1)^3+(d+4*b+18)`. Applying the existing cubic comparison to those
fixed coefficients yields the same supplied-tower conclusion and one fixed
small-input allowance. Thus even fixed-height elementary compiler growth is
stronger than necessary. The implementation target may use a coarse
polynomial-height tower bound obtained by structural induction; it need not
optimize repeated packet copying. The two new public supplied/small corollaries
state the stronger constant-k special case; the general k theorem is the
interface for a length-dependent height.

The crucial remaining distinction is rank compression. The checker uses binary
sort labels, whereas `encodingSize` charges their values. The old complete
support bound counts copied occurrences in the expanded certificate. Instead
bound generated labels by a small support extracted from the original full
source, including the computed product ranks. Then the returned literal
subject can retain a polynomial bound even when its typing certificate grows
elementarily. Neither this support theorem nor the compiler's required height
bound has yet been proved. The new theorem does not assert either of them.

## Why arithmetic now leads the plan

Both routes still need the exact arithmetic trace and source-size comparison.
The direct route additionally lacks source-sensitive native admission and an
internal comparison with the specified target interpretation. The checked
conditional histories and continuation do not supply either theorem.

The arithmetic route avoids those native obligations, but has a substantial
replacement: actual bounded object-language deductions. In particular,
`PositiveNormalizationStratified.selected_classifier_grade`,
`application_classifier_bound` and `lambda_inputs_bounded` use regularity,
type stability, product inversion and conversion. A standard Rocq proof of
these facts does not bound the syntax/proof witnesses needed in EA. This is
the first hard feasibility test for stage 2, before expanding a general
arithmetic implementation. Equality transport must not normalize arbitrary
raw intermediate fields or silently use an unbounded common-reduct argument.

The recommendation is therefore EA bounded soundness → first-order H → the
specified J, with the native implementation retained as an alternative. This
is a dependency-based choice, not an impossibility theorem for the native
route or a claim that the EA proof is automatic. The [live plan](../../../../theories/self_consistency/README.md#current-plan)
gives four completion criteria; the [next work](NEXT.md) keeps stage 1's
unfinished source obligations explicit. Goal 4 remains complete. Goal 5,
native admission, and the old native checkpoints remain open.
