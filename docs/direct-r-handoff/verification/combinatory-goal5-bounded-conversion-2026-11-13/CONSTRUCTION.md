# Bounded conversion witnesses for stage 2

This checkpoint supplies native finite witnesses and structural bounds for
conversion and typing inversion. **Stage 2 remains open:** it does not contain
an EA deduction of type transport, normalization soundness or consistency.
The exact source predicate, cut sentence and specified interpretation J are
unchanged.

## Counted conversion diagrams

`CertificateConversionBounds` counts the Reduce leaves of an accepted original
`EqualityCode` as r. Using the original annotated parallel-reduction diamond,
it constructs a common reduct reached from each endpoint in exactly r parallel
steps, allowing reflexive steps. Transitivity composes a rectangle whose side
lengths add; symmetry exchanges its sides. No typing or normalization premise
is needed, including for the certificate's arbitrary intermediate terms.

A parallel step increases structural term size at most exponentially. Thus
the common reduct has at most `tower(r,nodes(t))` nodes from source endpoint t,
and the analogous bound from the other endpoint. Sort rigidity and product
component joining follow from these counted diagrams. Product projection
preserves the path length.

`CertificateParallelTraces` gives concrete finite instruction data, an
executable endpoint-matching checker and constructive trace existence. Each
instruction retains its annotations and has weight at most twice its source's
node count. A checked k-step trace from t has structural mass at most
`3*k*tower(k,nodes(t))`, including list cells. Its intermediate terms satisfy
the tower bound; their literal ranks cannot exceed the initial literal rank.
The trace bound is proved once for arbitrary accepted traces and reused for
the constructed witnesses.

These are native existential witnesses with proved sizes. The development
does not yet give a costed joining algorithm, numerical serialization bounds
for the new instruction format, or its object-language arithmetic deduction.
It does not normalize every raw field of a conversion certificate.

## The original source controls the height

`ExplicitConversionBounds.compilation_rounds` bounds the conversion round
count by the original explicit equality derivation's measured size.
`binary_source_join` composes this with the faithful quotation and original
binary codec. For binary length L of that equality derivation, there are
joining traces with:

- at most L parallel steps on either side;
- at most `tower(L,L)` nodes in the common reduct;
- combined trace mass at most `6*L*tower(L,L)`.

This does not use the potentially much larger size of the six-rule compiler
output as the tower height. The theorem concerns an original equality
derivation; a bound for every later equality created during typed transport
still requires tracking its origin.

Raw renaming and substitution preserve the number of rounds exactly.
Pointwise replacement by equal arguments costs at most the subject's node
count times the argument round bound. In particular,
`equal_substitution_rounds` bounds the actual equality-substitution operation
by `nodes(B)*rounds(e)`. This identifies the copying factor that subsequent
typed-transport bounds must account for.

## Exact inversion of checked typing certificates

`CertificateInversion.peel` strips the outer conversion wrappers and returns
the actual remaining constructor certificate plus optional conversion
evidence from its classifier to the input classifier. A missing link means
literal equality. This avoids allocating a redundant reflexivity certificate.
The checker accepts the returned certificate at the same subject, and
`peel_mass` proves that its mass plus the link mass is at most the input mass.

The specialized results retain the original checker and return actual checked
premises:

| Result | Extracted information |
| --- | --- |
| `product_grade` | Domain and codomain certificates and the exact equation `s = max(a+1,b)` |
| `product_grade_zero` | Refutation of a product checked at U0 |
| `variable_conversion` | Conversion from the actual contextual lookup to the supplied type |
| `lambda_conversion` | Annotation/body certificates and conversion from their product type |
| `application_conversion` | Function/argument certificates and conversion from the substituted codomain |

All specialized witnesses have a joint mass bound inherited from `peel_mass`.
Their proofs do not invoke native type correctness, type stability, subject
reduction or normalization. The source libraries retain their existing native
metatheory and are unchanged.

## What the rank-transport gate still requires

The three original lemmas in `PositiveNormalizationStratified` remain the
integration targets. Product inversion and conversion joining now have
explicit finite witnesses. The remaining difficult link is **typed transport**:
construct checked typing/classifier certificates along the joining paths and
compare their classifiers with a bound tied to the original source.

Reuse the existing classifier packets, substitution and binder-transport
constructors. The next construction must replace the uses of
`type_stability` in `selected_classifier_grade`,
`application_classifier_bound` and `lambda_inputs_bounded` with bounded
certificate transformations, including the needed subject-reduction and
typing-uniqueness witnesses. An expanded certificate's mass is not an
acceptable substitute for an original-input tower-height estimate.

Then encode those witnesses and their bounded invariants in the independent
EA calculus and construct the actual deductions. The native results here are
inputs to that work; they do not establish derivability in EA. The subsequent
supplied-tower soundness, exact cut sentence, first-order H transfer, specified
J interpretation and final Hilbert/MM0 export remain open.
