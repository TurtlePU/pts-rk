# Base-stage peak syntax and complete recorded resources

This gate bounds the actual instrumented stage-zero substitution and stage-one
application workers. It retains all raw outcomes, including malformed-input
failures, eager sibling calls and the rejecting application callback. Original
programs, typing, annotations, encodings and declared primitive charges are
unchanged. No success, typing or native-admission premise is required.

Let `P(s) = 16*(s+1)^5` be the existing primitive envelope, and let `E(k,s)`
iterate it `k` times. `PositiveNormalizationPeakEnvelope` proves composition,
monotonicity, strict-child and local-operation bounds, together with
`E(k,s) <= 2^(2^(s+3+3*k))`. Iteration depth and input size remain separate.

`PositiveNormalizationTraceBounds` derives recorded field volume and serialized
history size from peak frame volume and the number of actual calls. It separately
composes the local primitive charges. `PositiveNormalizationFrameBounds` packages
these two invariants as `PeakWork C r`: peak frame volume is at most `C`, and
total declared primitive charge is at most `C * main_calls r`. Its generic frame
lemma bounds the literal stage, scope, cutoff, subject, certificate, replacement,
optional result and extra target fields. Concrete output lemmas reuse the
previously accepted certificate bounds and exact worker erasure.

`PositiveNormalizationBaseResources` proves `PeakWork (E(2*k+1,s))` for the three
stage-zero substitution families and stage-one application, where `k` is the
original source-certificate size and `s` bounds stage, cutoff, scope, unary
term-encoding sizes and serialized certificate sizes. The actual serialized
term code may be up to `3*s`.
Induction follows strict certificate children. Each child receives input cap
`P(s)`, independently of its accumulated history. Actual witness-target
computation and substituted callback subjects are bounded where evaluated.
The stage-zero callback still creates a recorded frame before rejecting; the
proof includes that frame. Stage-one application follows its expansion spine
and invokes stage-zero substitution at most once.

`PositiveNormalizationBaseResourceBounds` combines this result with the accepted
linear call counts and quadratic output-size bound. For normal substitution
and application, under the existing `inputs_bounded` cap `s`, it proves both

```
run_resource encodeN r                    <= E(2*k+2,s)
code_size (encode_history (execution r))  <= E(2*k+2,s)
                                         <= 2^(2^(7*s+9)).
```

The last inequality uses `k <= s`, already supplied by the input cap. The
polynomial accumulation step adds calls, field volume, declared primitive
charges and optional output size only after the independent data analysis.
It does not feed accumulated work back into a callback's input size.

These are fixed double-exponential bounds for complete **recorded resources**
of the two base workers. They do not bound serialization time, bit operations,
unrecorded transformed subjects or native lifting/substitution/checking proof
witnesses. The corresponding sharper bounds at higher stages and through the
source producer remain open. Successful formation-grade agreement from the
preceding gate may be used only after deriving success; original stored stage labels still need
their own size bound. No internal arithmetic-domain closure or consistency
inhabitant follows from this external resource result alone.

See [commands and acceptance evidence](COMMANDS.md), [independent review](REVIEW.md)
and the [remaining steps](NEXT.md). Goal 4 remains complete; goal 5 remains open.
