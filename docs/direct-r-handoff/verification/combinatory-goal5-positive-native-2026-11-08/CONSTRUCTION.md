# Positive-certificate beta-return component

This gate connects a literal certificate-building operation to native checking
traces and low Boolean validity. It covers the lambda-return continuation after
its lower-grade substitution call has completed. Full native worker coverage,
bounded trace admission and internal consistency remain open. The
[fresh acceptance](acceptance/final.json) passes all 137 public reports
(220 total), 50 sources/51 objects, complete recursive VM checking and exact
pristine assumption comparison. The only inherited assumption is dependent
functional extensionality; no new axiom or unsafe entry appears. All 2340 prior
proofs are preserved. [Commands and evidence](COMMANDS.md) retain actual
results and focused attempts. This is dependency-closure acceptance, not full
repository CI.

## Partial correctness without source typing

[PartialSoundness](../../../../theories/self_consistency/PositiveNormalizationPartialSoundness.v)
reuses the actual all-rank workers. `apply_at_safe` and `substitute_at_safe`
prove that successful executions preserve positive Boolean checking, assuming
accepted input certificates. They require no original typing, context
well-formedness or classifier-rank premises. Mutual structural proofs handle
annotations, product bodies, every binder cutoff and literal weak-head
targets; `witness_target_sub_with` supplies target/substitution commutation.
The worker may fail. The earlier typed theorems remain responsible for
guaranteed success and external source admission.

This separates two future native obligations: partial execution safety can
follow the raw operation, while original typing and resource bounds justify
that enough successful execution evidence is available. The separation does
not turn external safety into a native term automatically.

## The actual return and its checking evidence

[FrameCode](../../../../theories/self_consistency/PositiveNormalizationFrameCode.v)
defines the three-input native operation whose quoted output is exactly
`encodeN (NExpand (WBeta da du) q)`. The operation's complete type has rank 4.
Its encoded output tree has size

```
6 + code_size (encodeN da) + code_size (encodeN du) + code_size (encodeN q).
```

This counts the returned code tree; it does not bound substitution time,
native reduction time, trace size or the resources needed to produce `q`.

[TraceAgreement](../../../../theories/self_consistency/PositiveNormalizationTraceAgreement.v)
gives an external three-family trace for original scoped terms and finite
certificates. Its nine positive grammar clauses and sort/variable mismatch
clause agree exactly with `checkN`, `checkA` and `checkW`, including false
answers. A W trace also identifies the literal `witness_target`. Every
successful positive check has a trace; no completeness claim covers every
rejection, malformed raw field or `witness_target = None` case. Decoded raw
fields and quoted encodings agree with the existing Boolean `valid` checker.

`beta_return_actual` starts with accepted annotation, body and argument
certificates and an actual successful `substitute_at k` result. Partial
soundness derives acceptance of that returned child. The theorem identifies
the actual `apply_at (S k)` result and constructs its trace and raw Boolean
acceptance. Output acceptance is a conclusion, not a premise.

## Native terms and their scope

[NativeTrace](../../../../theories/self_consistency/PositiveNormalizationNativeTrace.v)
encodes the same ten clauses with literal raw term/certificate codes and
Boolean answers. Its W-beta clause uses the independent original annotated
source-substitution relation at cutoff zero. It stores annotation and
argument checking traces; expansion combines the W trace with checking at
the actual substitution target. The mismatch clause returns false, and
ordinary recursive clauses propagate false answers. Raw numeral/scope
validation and total parsing are separate obligations.

The native trace has motive rank 4 and fibre rank 16. The independent
substitution guard has fibre rank 14; the resulting recursive constructor
types have rank 17. The three leaf constructors have type rank 16.
[NativeValidity](../../../../theories/self_consistency/PositiveNormalizationNativeValidity.v)
folds traces to `Can2` for their actual answers, using the rank-4 motive
`Unit3 -> Can2`. Canonicality is derived, including for the false leaf.
It is not assumed as a field, and does not assert truth.

[NativeFrame](../../../../theories/self_consistency/PositiveNormalizationNativeFrame.v)
constructs `N(source, frame da du q, (ea && eu) && eq)` from independent
substitution evidence and the three child traces. No complete output trace
is supplied. Its separate validity term derives `Holds ((ea && eu) && eq)`
from child `Holds` proofs, obtaining the needed guards from those traces.
`Holds` remains rank 1; the complete completion/validity types have rank 17.
The validity theorem's conclusion is `Holds` of the answer; the completion
theorem associates that answer with the computed output code. This is not a
standalone theorem that an arbitrary raw native trace implements the external
scope parser or Boolean checker.

The child `q` trace is legitimate evidence for an already completed recursive
substitution state. It does not supply that recursive computation, prove its
native safety, or establish that any admitted source has enough resources.
In particular, `Gen4` generation evidence does not automatically construct a
rank-16 checker trace: its rank-4 motive cannot simply be instantiated with
that trace family. An adequate opened-algebra or bounded-history interface
and its admission must still be constructed; this is an unresolved interface,
not an impossibility claim about all such constructions.
The matching external/native grammars alone do not constitute a checked
quotation-realization theorem. Those remaining interfaces are listed in
[NEXT.md](NEXT.md). Goal 4 remains complete; goal 5 remains open.
