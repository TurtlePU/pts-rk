# Growth diagnosis and the next resource obligation

2026-11-08. The seven modules pass [fresh source-only acceptance](acceptance/final.json),
full recursive kernel checking and exact pristine assumption comparison.
The numerical growth lemmas diagnose the existing **upper-bound function**,
not the size or running time of any actual execution.

## Checked comparison

Write `P(x) = 16*(x+1)^5`, `A_r = application_envelope r`, and
`S_r = substitution_envelope r`. These are the literal functions from
[ExecutionEnvelope](../../../../theories/self_consistency/PositiveNormalizationExecutionEnvelope.v).
[EnvelopeOrder](../../../../theories/self_consistency/PositiveNormalizationEnvelopeOrder.v)
proves stage and input domination for positive caps. Positivity is necessary:
`A_0(0)>0` but `A_1(0)=0`.

[EnvelopeGrowth](../../../../theories/self_consistency/PositiveNormalizationEnvelopeGrowth.v)
uses the existing `Bounds.tower`, with `tower 0 x = x`, and proves:

```
pre_cap x = iterate P (2*x) x
2 <= x -> 2^(2^(2*x)) <= pre_cap x
1 <= x -> tower (2*pre_cap x) (pre_cap x) <= A_2(x)
1 <= x -> A_2(x) <= source_envelope x
```

The last inequality concerns the actual
[SourceResourceBounds.source_envelope](../../../../theories/self_consistency/PositiveNormalizationSourceResourceBounds.v),
not an alternative recurrence. `source_envelope_growth` combines them.
The short proof uses `P(x)>=2*x`, `P(x)>=x*x`, `A_1(x)>=2^x`, and therefore
`S_1(x)>=tower (2*x) x`.

The mathematical asymptotic consequence is that this coarse envelope cannot
itself have a tower upper bound of fixed polynomial height in `x` with a
polynomial top argument. That asymptotic formulation is not a separate Rocq
theorem here; the exact displayed inequalities are checked. Neither implies
a lower bound for `produce`, `apply_at`, their histories, or native witnesses.
In particular, it does not show that goal 5 is impossible.

Focused evidence: EnvelopeOrder `01`, source
`9bce89686f8925b5b6c83ae9dc592d63310b71653bf1d2462445a140744d8608`;
EnvelopeGrowth `03`, source
`56705b4ff835b397430e80b2d20255e9a739e424002f04eaf2869da6dcddfbb6`.
All three growth attempts, including the first proof-inference failure, and
their actual tool completions are retained under
`_build/positive-source-resources-20261108/envelope-growth/`.

## What the intended resource contract requires

[The arithmetic draft](../../../../theories/self_consistency/README.tex)
specifies (BS) using an actual supplied tower of height `floor(p/2)`, and
(WBS) using a fixed polynomial in the binary length of `p`. More generally
an elementary height eventually below `floor(p/2)` suffices. The exact
comparison involves the encoded proof number and the supplied tower sequence;
the inequalities above alone do not establish or refute that comparison.

`RankCompression.compression_preserves_bottom_acceptance` and
`compressed_label_bound` retain original typing while bounding numerical
sort labels by finite support. They do not bound generated normalization
certificates or histories. The new
[SourceCompression.compressed_source_input_bound](../../../../theories/self_consistency/PositiveNormalizationSourceCompression.v)
proves `source_input <= 64*(N+1)^3`, where `N` is the original closed raw
certificate's serialized code size. Its resource and history corollaries use
the literal rank-compressed certificate and require no acceptance premise.
This polynomial input bridge does not make the excessive resource envelope
affordable.

The draft explicitly permits soundness witnesses outside the relativized
domain. Thus requiring the domain to contain every normalization output, or
requiring a fixed-rank total normalizer, would add an unnecessary obligation.
What is needed is sufficient bounded reasoning from the independently supplied
resource certificate. Route B still requires an independently defined domain
`D`, a fixed sentence `K(C)`, standard admission and the precise closure laws
used. Existing finite observations in sections 1–5 of the original and
harmonized arithmetic manuscripts do not establish arbitrary-height tower
totality or this internal domain comparison.

## Separate returned data before rebuilding typed bounds

The current recurrence repeatedly feeds a whole child resource—stored history
plus primitive charge—back into the cap for a later callback. The callback
consumes its actual syntax and returned certificate, not that history. Source
production also adds child histories while passing only their returned
certificates to application. This conflation can explain much of the growth.

The accepted `PositiveNormalizationSubstitutionBounds.substitute_zero_certificate_bound`
already gives `size(output) <= size(d)*size(du)` for successful stage-zero
substitution, independently of typing. The new
[OutputBounds.application_one_certificate_bound](../../../../theories/self_consistency/PositiveNormalizationOutputBounds.v)
now proves that `apply_at 1 ... df ... du = Some out` entails
`size(out) <= 4*size(df)*size(du)`, with no typing or checking premise.
Its `application_one_result_bound` corollary covers every raw option result,
assigning size zero to `None`.
The neutral case adds its certificate inputs, the lambda case wraps the
stage-zero product, and expansion adds its step certificate along one spine.
This focused-checked polynomial **returned-certificate** bound is already
sharper than using the coarse whole-history resource as its estimate.

The next merged obligation is a joint bound for returned certificate size,
peak actual subject/target size, and accumulated history/declared charge.
Callbacks must receive caps for actual inputs; completed sibling histories
must be accumulated only as resource totals. Retain arbitrary raw inputs and
`None` outcomes, literal annotations, every cutoff, and actual beta-target
substitution work. First derive and compose this sharper recurrence through
the existing source producer, then compare its growth with the supplied
tower budget. If it still exceeds the intended resource, use original typing
and actual formation grades to refine the admitted-input analysis. The present
result does not establish that typed refinement is indispensable.

An optional later comparison is stability of successful outputs when the
stage increases, for the literal `workers`/`apply_at`/`substitute_at` in
[Stratified](../../../../theories/self_consistency/PositiveNormalizationStratified.v).
This is prospective, not proved here. Output equality alone would not transfer
resources: [Execution.fields](../../../../theories/self_consistency/PositiveNormalizationExecution.v)
records the stage. A useful strengthened result
would identify the call-tree shape and primitive charges modulo stage
relabelling, with an explicit bound for changed numerical stage fields.
Together with `workers_correct` and the original
[SourceCoverage.formation_budget](../../../../theories/self_consistency/PositiveNormalizationSourceCoverage.v),
that could compare the conservative
source-program stage with a smaller justified formation grade. It comes
after the returned-data recurrence, not in place of it.

Native auxiliary-witness sizes, internal bounded reasoning and domain
admission remain separate obligations. Neither a large total external
majorant nor existence of a successful history may be substituted for `D`.
