# Generation-retaining continuation iteration

The previous U7 existential state omitted Gen:U6. Packing generation into
that state raises its rank to U8, so its endomorphism misses the U8 tower
motive. This is avoidable: fix the observation type R:U6 before iterating.
For an independent P:C -> U4, use

`K(R,P) = forall x:C. Gen(x) -> P(x) -> R : U7`.

A transition takes x and its generation proof to the next raw code. Separate
one-step terms derive generation and P at that literal next code. Pulling a
continuation back along those three terms gives an endomorphism of K, of
rank U8. The existing native tower iterator therefore applies without a
stronger graph or any change to D. The generated intermediate state is
passed as arguments to the continuation; it is not packaged and eliminated.

## Checked construction

`PositiveNormalizationNativeContinuation.v` types the continuation family,
its transformer, the tower loop and the negative D consumer. R and P are
fixed outside the graph fold. `PositiveNormalizationContinuationRealization.v`
proves literal beta schemas for the transformer and closed loop, transport
to arbitrary original payloads, uniform repeated-step agreement, and exact
standard B / B+F execution counts using the existing count theorem. Actual
successive generation and validity terms are retained in that agreement.
These are statements about beta execution, not bit-runtime estimates.

`PositiveNormalizationContinuationPair.v` supplies a concrete instance from
the existing binary conjunction checker. Given a generated valid code a,
the transition pairs the current x with a. The original gen_pair constructor
derives next generation; the existing valid_intro rule derives next validity
using both independent generation witnesses. Neither next generation nor
next validity is a premise. The invariant is explicitly padded to U4.
The complete tower loop returns a U6 code/validity observation. Generation
is discarded only by that final observation; subsequent loop phases must be
composed at the continuation interface if they need it.

This is a constructor case, not the complete positive-normalization/source
checker. The generic one-step laws remain parameters until each actual
machine operation supplies them. In particular, no total parser, binder
preservation, all-stage admission or consistency term is claimed.

## Roadmap consequences

Keep the existing independent resource domain and its same-witness downward
restriction. Do not rebuild prefixes or raise the tower motive to repair this
state-packing issue. Implement the actual machine through its terminal
consumer, with generation and the low invariant in the argument telescope.
The [three remaining checkpoints](NEXT.md) separate operational admission,
the restricted consistency sentence and exact target comparison.

All three new modules use the original annotated syntax and typing judgment.
Prior proof files, Agda/MM0 sources and the tower/domain definitions are
unchanged. [Fresh checking](CHECKS.md) covers all public declarations and
their complete dependency closure.

## Note revision

The research note replaces the chronological pilot log by the accepted
positive-certificate route, numerical bound, native domain, continuation
construction and remaining obligations. It retains the ordered-classifier
boundary, every original proof badge, all finite-fragment results and the
complete MM0 appendix. The old cut-transfer framework is an alternative
comparison route, not an assumed prerequisite of the direct construction.
The source is 1,329 words shorter (13,472 to 12,143 by whitespace count), with
78 Rocq / 207 Agda proof badges. [Document audit](note/audit.json).
