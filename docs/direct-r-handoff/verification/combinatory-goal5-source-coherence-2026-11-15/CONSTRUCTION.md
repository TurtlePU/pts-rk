# Source coherence and a finite classifier-cache layer

**Step 2 remains active and unfinished.** The nine-module checkpoint proves
source-local grade comparisons and finite weak-path transport. It supplies
neither the original-source supplied-tower comparison for all required typed
transport nor an object-language EA bounded-soundness deduction.

## Source-local comparisons

`ExplicitCompilerGradeCoherence` uses the existing sixteen-rule source's
formation and typed-equality premises before compiler expansion. Two actual
packets for the same subject with supports R and S give a type-comparison span
of height R+S; sort separation gives equality of their written grades.

The compiled body classifier therefore agrees with the Lambda rule's explicit
formation premise. Conversion and equality-conversion agree with the source
typed equality's sort. Context packets agree pointwise. At Application, the
literal extracted product parts have grades a,b with function classifier
`max(a+1,b)`, and the argument classifier has grade a. For source premise size
at most L, the comparison span is bounded by `4*L^2`. This is a span bound,
not a code-size or whole-run bound. No arbitrary-reduct type-stability theorem
or normalization assumption supplies these comparisons.

## Finite extra cache layer

The earlier main-premise cache leaves classifier payloads as ordinary original
certificates. The new `payloads` predicate requires a main cache at each stored
classifier. Its recursion follows main premises; it does not recursively demand
caches of every classifier's classifier. `ready` combines it with the previous
main cache. Thus a ready certificate yields an actual main-cached classifier,
with strictly smaller depth and mass and no increase in span support.

`decorate_payloads` adds this finite layer. On accepted input it preserves the
original six-rule checker, exact subject/type fields, and the original producer
output. It does not assert equality of recorded execution histories.
`ExplicitCompilerPayloadCache` derives initialization from every accepted closed
original binary source. Put

```
L = bitlength(p)
R = 2*L^2*(3*L+1)
D = 9*L^2+9*L+1.
```

The ready translation has support at most `R*(D+1)`, depth at most
`D^2+4*D+1`, and mass at most `tower(3*L+10,18*L^2+25*L+98)`.
The source checker and original acceptance are unchanged.

Renaming, original annotated substitution and binder transport preserve the
appropriate payload invariant. Product, lambda and application views retain
cache, span, depth and mass assertions on the same actual extracted packets.
Dependent beta and function-position weak transport return a ready original
checked certificate. For input support R, depth h and mass/context bound M,
a weak step has support `3*R`, depth at most `3*h+3`, and mass at most
`mass(input)*beta_mass_bound(R,M)`.

`CertificateCachedWeakPaths` defines the finite weak-path runner and resource
recurrence once; `CertificatePayloadWeakPaths` reuses them. Both preserve the
exact target type along any accepted finite path. For path length k, the ready
output has support `3^k*R`, depth plus two at most `3^k*(h+2)`, and mass bounded
by the explicitly iterated recurrence. This is finite-path closure, **not** a
proof that its bound fits the supplied tower in original L.

## Remaining mathematical gate

The new cache makes stored classifiers available for the grade-comparison
arguments. Those arguments still require bounded parallel transport, followed
by a source-sensitive bound covering all reachable producer calls. Merely
inserting the repeatedly enlarged support radius as the height of a new tower
does not establish that bound. A failure of this upper estimate would not be
a lower bound for all constructions or an impossibility result for the route.

The endpoint remains actual `ElementaryArithmetic.derives []` data for bounded
soundness and the literal `C^(2S)`, including every checker-trace quantifier.
No such deduction is added here. A, C, J, the original PTS, the producer,
the note/PDF and the existing 2,557 proof files remain unchanged.

## Clarification of the earlier literature note

The hereditary-cache checkpoint's phrase “non-elementary boundary” was too
strong if read as a lower-bound claim. [Fujita's upper-bound paper](https://arxiv.org/abs/1701.00637)
constructs a fourth-level Grzegorczyk upper bound. It does not by itself rule
out a better bound for the construction needed here.

[Beckmann–Moser, MFCS 2024](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.MFCS.2024.21)
explicitly distinguishes counting steps from counting symbols. Its polynomial
confluence and exponential Church–Rosser upper bounds concern orthogonal
first-order rewrite systems. For lambda calculus it supplies an exponential
lower bound under the symbol-count measure, not the elementary upper bound
that would close our transport comparison. Applying its first-order results
would require a proved translation preserving the needed binder congruence
and dependent typing; the existing Hilbert correspondence is not that result.
Neither reference is a premise of the checked proofs.

[Fresh acceptance and exact evidence](CHECKS.md).
