# Literal Hilbert completeness: remaining deduction obligation

29 October 2026. This records the actual boundary after the new applicative
extraction, seven neutral-head contractions, product exposure and internal
regularity proofs. It is not a completeness theorem or an impossibility result.
Line references below are to `theories/CombinatoryLogic-rk/`; source hashes are
recorded in `deduction-sources.json` next to this file.

## What the new proofs supply

- `HilbertApplicative.v:171,212,255`: an arbitrary contextual H+ proof yields
  an actual applicative code with a recursively typed `Headed` certificate.
  Major conversions and weakenings are removed; its subject reduces forward
  to the original subject, and the requested type reduces forward to its
  inferred type. All argument codes are retained, including their own
  recursive certificates. No native typing theorem constructs these proofs.
- `HilbertSpines.v:149`: each canonical product domain can be recovered from
  the corresponding convertible argument spine. Common reducts are used
  only to construct real H+ applications at forward-reduced domains.
- `HilbertNeutralSpines.v:142`: all seven neutral catalogue tails have a
  typed contraction at an arbitrary suffix and final universe type.
  `HilbertNeutral.v:18,21,42` records a strictly positive sequence of HEAD
  beta steps, hence both a genuine native reduction decrease and preservation
  of the EXACT annotated product target. A common reduct alone would not
  establish that latter property.
- `HilbertProductGeneration.v:101`: from an actual H+ proof of
  `Pi A B : U r`, construct an actual H+ proof of
  `lambda A B : Pi A (U b)` for some `b`. Its well-founded proof uses native
  strong normalization only after independent H+ soundness. Native typing
  does not supply a missing H+ premise.
- `HilbertRegularity.v:14`: correctness of types is now derived internally
  by induction on the original H+ proof, using that product-exposure theorem
  in the application case.

The worker's final incremental milestones are `check13` (recursive Headed
and Convertible), `check21` (the strengthened head-only contraction helpers),
and `check22` (the full seven-case spine table). Each actual compiler attempt
has a source snapshot, command, exit and log. These are bounded incremental
checks, not a replacement for the root's separate fresh acceptance. Failed
attempts include ordinary proof/parser errors, two Dune-lock failures before
the compiler, and one runner-root preflight error; none was suppressed.
The combined `check13` and `check21` commands returned exit 1 after their
named helper module compiled successfully, because a later consumer still
had an error. `check22` returned exit 0. Their logs retain that distinction.

## The exact missing rule

The next required theorem is the genuine H+ deduction theorem:

```text
Derives (Gamma & A) M B
  -> Derives Gamma (lambda A M) (Pi A B).
```

The source of the input is the independent eight-constructor H+ derivation
(`ContextualHilbert.v:20`), not original native typing. Its start lemma
(`ContextualHilbert.v:166`) supplies a sort for `A`. Native completeness would
then follow by induction over the six original typing rules, with an actual
H+ context certificate: original typing alone permits the universe/variable
rules in ill-formed open contexts. The closed target uses the empty context.

The existing `HilbertAbstraction.application_abstract` (`:202`) correctly
constructs the dependent S application but requires actual derivations of

```text
lambda A B       : Pi A (U b)
lambda A(lambda B C) : Pi A(Pi B(U c))
lambda A F       : Pi A(Pi B C)
lambda A G       : Pi A B.
```

The new regularity/exposure theorems construct the required intermediate
classifier families at the extended context. They do not establish that
abstracting those newly generated derivations is a smaller recursive call.
Calling the desired deduction theorem on them without such an argument
would be circular. No theorem with this missing property as a premise has
been installed as a claimed solution.

## Why whole-product exposure does not prove arbitrary prefix exposure

The tempting stronger statement changes a product inside an arbitrary literal
lambda prefix. A partially saturated dependent S makes the missing step
visible. After five arguments its body is

```text
lambda x:A. f x (g x).
```

This is the actual subject in `HilbertAbstraction.application_assembly` and
`substitution_abstract_beta`, immediately before `application_abstract`.
Suppose its open body reduces to `Pi B C`. Whole-product generation can be
used in `Gamma & A` to produce the exposed `lambda B C`. Producing
`lambda A(lambda B C)` back in `Gamma` is the deduction step again.

This identifies the circularity of that direct argument; it does NOT prove
that a more refined component-genealogy/prefix algorithm is impossible.
Such an algorithm would have to construct the modified outer combinator
and prove a well-founded decrease for every partial neutral prefix, including
S, rather than merely invoke the newly exposed body's abstraction.

## Why naive tree size or height is insufficient

The checked S contraction is

```text
S A B C f g x  ->+  f x (g x).
```

Counting only application nodes in ordinary unshared code trees, the two
counts are

```text
6 + a(A)+a(B)+a(C)+a(f)+a(g)+a(x)
3 + a(f)+a(g)+2*a(x).
```

The second can be larger when `x` is large. With head height zero and
application height `1+max`, if the last argument dominates all the earlier
arguments, the original spine has height `h(x)+1`, whereas the contracted
body has height `h(x)+2`. These are direct arithmetic analyses of the
displayed code shapes, not newly kernel-checked quantitative theorems.
Typed arguments can be enlarged while preserving their type, for example
by repeated applications of the already typed identity combinator.

The new native-SN argument avoids this problem for neutral SUBJECT
shortening: each contraction is an actual positive beta reduction. It does
not automatically extend to changing a subject into a classifier/exposed
family, which need not be a reduct of that subject.

## A concrete rigorous continuation

One viable route is to formalize the sharing-aware proof measure used by
Bunder--Dekkers: application length and similarity length count the specified
repeated/similar minor derivations once. Their definitions and measured
regularity/exposure lemmas occur in Definitions 8.3, 8.6--8.7 and Lemmas
8.8--8.9, followed by deduction in Lemma 9.1. See the
[primary paper](https://lmcs.episciences.org/839/pdf), pages 13--18.

The missing formal deliverables for that route are concrete:

1. A finite representation of major-premise chains with sharing of actual
   minor proofs, an erasure to the existing `Derivation`, and a proved
   well-founded measure. No new inference rule or trusted typing oracle.
2. Representability/shortening for every H+ proof, including the bookkeeping
   for conversion/start/weakening and similarity of finite exposure heads.
3. Measured correctness of types and product exposure: their output
   certificates must be no larger in that chosen measure. The existing
   unmeasured theorems do not imply these inequalities.
4. Well-founded deduction using those inequalities; then product formation
   follows from `HilbertAbstraction.product_formation` (`:83`). The existing
   constant/S assembly proofs can be reused, with their premises derived.
5. Original six-rule completeness in valid contexts, then the exact closed
   `Typing.typ -> CatalogueCompact.Derives` theorem using the already checked
   empty-context and compact-catalogue equivalences.

A different well-founded relation is acceptable if its preservation under
classifier formation and partial-prefix exposure is actually proved. Mere
tree size, height, native SN of the original subject, or an assumed successful
abstraction certificate is not that proof. This report does not claim the
paper's particular measure is the only possible method.

Finally, even that Rocq completeness theorem would not itself be the entire
requested MM0 deliverable. The actual correspondence translation/proofs at
the literal MM0 layer remain a separate acceptance item; specification
checking and examples alone are not general metatheorems.
