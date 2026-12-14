# Next work: finish the arithmetic source contract

The primary route is now EA bounded soundness, first-order H transfer, the
specified interpretation, then Hilbert/MM0 export. See the [reassessment](REASSESSMENT.md)
for the checked numerical improvement and the obligations it removes.

**First remaining obligation:** prove a joint size/support/work bound for the
actual full-source compiler, in terms of the original binary length L. Start
with its simultaneous certificate substitution and binder/context packets;
carry source-rank support through the same proof. The complete target is fixed
constants a,b,c,d, an acceptance-preserving compression, and

```
source_input empty compiled_compressed <= tower (c*(L+1)^3+d) (a*(L+1)^3+b)
encodingSize (subject compiled_compressed) <= a*(L+1)^3+b.
```

Prefer compressing the original full source before elaboration if this makes
the bounds simpler: its literal subject and rank support are still small.
That option needs preservation of every full-source rule and control of the
compiler's generated ranks; it must not assume that compilation commutes with
an arbitrary sort relabeling. Post-compilation support control is another
valid implementation of the same contract, not a second mandatory proof.

Bound the selected executable reconstruction/compiler/relabeling implementation
as well. Constructive accepted-input translation is not a runtime bound.
Copying classifier and context certificates must be charged. The new
`closed_elementary_source_tower` gives height
`(c+4*a)*(L+1)^3+(d+4*b+18)`. Apply the existing cubic supplied-tower and
small-length lemmas to it. The new `closed_elementary_source_supplied` and
`closed_elementary_source_small` are its constant-height special cases. A
coarse polynomial-height bound is sufficient; optimizing to an elementary
compiler bound is optional. Do not try to discharge the old `compiled_size <= L`
premise with the raw codec's tree-size bound, and do not pad the original proof
number.

**Other remaining stage-1 obligation:** define the literal variable-bounded,
predicate-only checker-trace formula A, prove standard exactness, and derive
its sound direction in an independent EA calculus. All trace witnesses occur
in C. A must describe the existing source checker, with no added normalization
or successful-run condition.

Stage 1 closes only when both obligations are proved. The native K/J domain
comparison is no longer on this route. The actual implementation of J and the
transferred deduction remains required before claiming the final closed term.

Before broad stage-2 implementation, settle bounded selected-variable and
lambda/application type transport, with explicit induction formulas and bounds
for the needed classifier, conversion and product-injectivity witnesses. The
existing unrestricted Rocq theorems cannot be substituted for those deductions.

Next exact read:

```sh
sed -n '55,190p' theories/self_consistency/CertificateSubstitution.v
```

For incremental checks, use the unchanged `tools/check-rocq-dev.sh` and its
hash-checked warm dependency workspace. The current source/resource acceptance
is frozen in [acceptance/final.json](acceptance/final.json); new source changes
need their own feedback and fresh acceptance. No checker is left running at
handoff.
