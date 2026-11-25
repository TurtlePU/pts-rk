# Normal-form substitution algebra and auxiliary typing views

**Step 2 remains active and unfinished.** Five modules test a replacement for
repeated general conversion joins. They do not prove all-source admission,
the supplied-tower estimate or an actual EA deduction.

## Readback algebra

`NormalizationReadbackScripts` proves that any successful full readback is
normal, has an accepted expansion-free certificate, and is unique for its raw
subject. Its output size is bounded by the input script's serialization.
`quote_normal` constructs the literal certificate for a normal term. Unlike
original positive-certificate acceptance, readback success does not require
normalization evidence for fields erased by a head contraction. These are
explicitly auxiliary scripts, not accepted strong-normalization certificates.

`NormalizationScriptWorkers` lifts partial operations on normal forms to these
raw scripts. The exact relation covers both failure and successful readback.
It retains the original syntax and head target, but deliberately omits erased-
field checks. Its role is algebraic equality only. The original strong worker,
checker and source predicate are unchanged. No reverse implication from this
weaker success to original-worker success is asserted.

`NormalFormAlgebra` uses the actual computed scripts, without Choice, to prove:
normality of returned forms; agreement between successful runs at different
stages; composition of substitution; compatibility with application; and the
binder/argument substitution law needed for dependent application. These are
success-conditional laws. They do not promise that a reordered computation
succeeds. The proofs compare readbacks of literally identical raw expressions
using the original replacement identities, without a general confluence join.

## Auxiliary typing data

`NormalizedTypeJudgments` keeps raw annotated subjects, normal-form types and
normal contexts. Its finite data retains normalization certificates for lambda
annotations and application arguments, domain/codomain formation, and an
explicit result-type classifier at application. There is no conversion rule
in this auxiliary representation. Every additional field must be constructed
from the unchanged sixteen-rule source; it is not an assumption on source
acceptance. No source-coverage theorem is claimed at this checkpoint.

The module proves normality of types and literal uniqueness of types and
classifier grades. `NormalizedTypeViews` returns actual finite data for product
parts, lambda domain-rank decrease and the application result-rank bound.
The variable view uses a classifier already in the same context; full selected-
variable transport through enclosing binders still needs renaming/weakening.
The lambda body's auxiliary context uses the normalized annotation; the raw
annotation remains in the subject and its certificate is retained. These are
not new rules or changed contexts for the original PTS target.

## Remaining construction

First prove renaming, weakening and the context/type substitution operations
for this data. The normal-form substitution law above handles dependent result
types; it does not itself construct successful operations. Prove preservation,
readback preservation and strong-worker admission together using domain-rank
recursion, retaining all discarded annotation/argument obligations. Then build
term/type/typed-equality evidence simultaneously from all sixteen source rules.
Application must construct its stored result-type classifier by the lower-rank
substitution construction; simply taking that field as a source premise would
leave the goal open.

All auxiliary witnesses and operations must fit an explicit tower bound in the
original binary source length. No type normalization theorem may be assumed,
and this auxiliary judgment must not replace original target typing. After
that contract, construct actual independent EA bounded-soundness and fully
relativized literal `C^(2S)` deduction data. The readback experiments do not
change that exit condition.

[Fresh verification](CHECKS.md) covers 33 canonical sources and 34 objects.
All 2,573 preceding proof files are unchanged; five additions give 2,578.
