# Next: general native certificate traversal and forward validity

See `COMMANDS.md` for this gate's actual verification status. The source
substitution relation is independent of resource proofs: `Subst k v M M′`
uses the CURRENT replacement, visits both original binder annotations, and
shifts that replacement under each binder. Its consumers construct source and
output generation and compute the output by folding actual constructor data.
Standard realization identifies that computation with ORIGINAL `subst_at`;
scope is constructed separately for standard original inputs and the computed
output. There is no arbitrary-native scope/no-junk or generation-to-scope
theorem.

Keeping source substitution separate is a reusable design choice, not a
logical necessity. A combined traversal could perform the same annotation
work. Neither approach can omit it or replace it with target formation.

## First concrete gate

Implement mutually recursive native `Walk` and `Arguments` drivers together
with their semantic elimination design. Keep literal cutoff, current source
input/output, input/output certificate, input stream, ordered use log and
remaining suffix as indices. Independent constructor evidence must determine
the result; do not add output Analysis, Gen or Valid as fields.

- Sort returns the constant certificate without consumption. The resource
  worker rejects products even though source substitution handles their
  annotations and bodies.
- Selected variables consume exactly one opaque replacement certificate,
  retain its label/proof pair in the log, and leave the literal tail. Never
  recurse into the inserted proof. Use the genuine lift chain to construct its
  Analysis at the current binder depth from compatible base evidence.
- Other variables reuse reversed `Index.Lift k j i`, preserve the certificate,
  and consume nothing.
- Lambda transforms its annotation through source `Subst`, increments the
  cutoff, shifts the current replacement through a genuine source-lift edge,
  and recurses on its body certificate. Annotation traversal consumes no
  occurrence slots.
- Application visits the function first, then every argument-certificate
  occurrence from left to right. Each child rest is literally the next child's
  input stream. Actual plain-list append combines use logs; repeated equal
  labels still have distinct proof slots. Nil preserves the suffix.

The checked selected-only Arguments family supplies reusable operations, not
general-source coverage. Preserve explicit malformed-shape/list, shortage,
unsupported-product and unused-stream outcomes when extending the interface.
Structural failure and a positive Analysis with false residual are different.

## Semantic contract and ranks

Choose the general driver's motive before fixing its constructors. Existing
source `Subst` has motive U4 and existing selected/unselected drivers have
motive U6; their high complete type ranks do not grant elimination into an
Analysis fibre. A direct source-Analysis-to-target-Analysis motive, or a proved
opened-algebra construction, must actually type-check. Account for stored lift
chains and all operation guards when checking complete ranks. Do not replace
this construction with a callback that assumes target Analysis.

From independent source Analysis, ordered compatible replacement evidence,
and genuine operation drivers, construct the exact target Analysis and a
native map forwarding the SAME U1 Valid predicate. Derive required classifier
agreement from actual comparison truth, not merely Can2. Track the ordered
context splice and literal residual programs. Standard coverage must apply
the actual native terms to the computed external `walk` result, its exact log
and untouched suffix; an existentially chosen target certificate is weaker.
Construct output generation and any needed scope so the result can re-enter
the next finite step without desired-output assumptions.

## Retained boundaries and later obligations

Rejected sources can become accepted. Ordered enclosing-binder classifiers
need not survive arbitrary contextual beta literally. Keep these checked
counterexamples; do not promise universal rejection preservation or literal
context equality. Stronger reverse transport/regularity is not a prerequisite
to this first forward gate.

Then compose finite schedules/reentry, establish resource adequacy for all six
ORIGINAL PTS rules (including dependent application and conversion), prove
type-sensitive Bottom separation and uniform internal soundness, and construct
the exact consistency inhabitant with its construction verified in MM0.
External computations, local native graphs and bounded instances alone do not
complete those obligations. Preserve prior proof bytes and all source/failure
evidence; final acceptance retains exhaustive assumptions, full recursive VM,
fresh pristine comparison, source/Git preservation and registration checks.
