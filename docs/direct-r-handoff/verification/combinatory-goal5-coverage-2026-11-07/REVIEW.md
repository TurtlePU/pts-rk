# Independent source review — typed equality and serialization

7 November 2026. Read-only review of these frozen sources found no logical
or codec defect within their stated one-way scope:

| Source | SHA256 |
| --- | --- |
| [TypedEqualityCertificates.v](../../../../theories/self_consistency/TypedEqualityCertificates.v) | `4cf997b7965c7d8cc9991d2e70e3e848b600ba67f4942fb7a408ab0e431ab163` |
| [TypedEqualitySerialization.v](../../../../theories/self_consistency/TypedEqualitySerialization.v) | `43a57804d9415d548b5d61f8cee0a1f9cd08db1e79d81c3362894ddba77e02b9` |

This is source review, not a substitute for fresh compilation, assumption
coverage or recursive kernel checking. Verification status is recorded separately.

## Certificate logic

The mutually recursive finite syntax retains the original annotated six typing
rules. `TypedStep` checks independent certificates for the actual StepCode
source and target at one literal classifier. Transitivity checks both its
actual endpoint junction and equality of classifiers. `EqConvert` checks a
separate typed equality between the old and new classifiers at the displayed
sort; its endpoint theorem uses the original conversion rule. Typing conversion
likewise checks its type equality at that sort. No semantic soundness,
normalization, desired terminal judgment or original typing derivation is a
certificate field.

`erase_subject`, `erase_type` and `erase_equality_endpoints` retain the literal
syntax, including annotations and dependent substitution. Erasure forgets only
the additional endpoint-typing and equality-conversion evidence. Accepted
certificates and equalities pass the old checker. A separate theorem proves both endpoints originally typed at the displayed
classifier; untyped equality alone would not provide these typings. Context formation has a separate checker;
arbitrary typing acceptance is not claimed to imply a well-formed context.

It is accurate to call this a concrete typed-equality certificate presentation
or candidate, with original soundness and external one-way erasure. Comparison
with all standard dependent congruence rules, proof-format completeness and any
associated size overhead remain unproved. The endpoint certificates are valid
explicit proof data; their redundancy relative to other rule presentations
requires an admissibility/translation argument.

## Raw coding and remaining boundaries

The mutual codec retains every displayed field and respects binder scope.
Reusing CConversion inside the equality grammar is unambiguous because that
grammar is selected explicitly. No carrier tag or PTS constructor changes.
Parsing is independent of acceptance; `raw_erase_input` therefore translates
parseable rejected inputs too. On accepted packed inputs it constructs an
accepted old input with the same context, subject and classifier. The closed
Bottom checker uses a bare scope-zero certificate, a distinct wire format from
the packed general input; `raw_bottom_erasure_checked` constructs its actual
accepted old output.

Encode/decode round trips and encoding injectivity are proved. This module
does not export the reverse decode/encode canonicality theorem. No native PTS
compiler, arithmetic trace formula, checker runtime bound or internal predicate
comparison is established. The final consistency sentence is not identified
merely by external erasure. The [semantic blocker](SEMANTIC-BLOCKER.md) remains:
these syntactic results do not construct an original-type observation or admit
original proofs into the terminating resource domain.
