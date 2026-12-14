# Relational R — Theorem 4

Read the [LaTeX-Markdown exposition](README.tex) or [compiled PDF](README.pdf)
for the carrier and observation infrastructure, the complete theorem,
the finite-separation and bounded-case proofs, deduction preservation,
nonfaithfulness, and verification boundaries.

Entry point:

```coq
From Interpretation_of_R.relational Require Import DirectRTheorem4.
Check Theorem4.theorem4.
Print Assumptions Theorem4.theorem4.
```

The unconditional theorem packages all relational axiom realizations,
preservation of the independently defined classical deduction system, ground
truth proofs and falsehood refutations, and a nonfaithfulness witness.
The target is the original `PTSrk.Typing.typ` at `Ranks.RankSorts`.

This directory includes the unary carrier, its evaluation, separation and
bounded-case proofs, and the relational source syntax, translation, equality,
axioms, deduction and countermodel proofs. It has no functional-library
dependency. Shared finite-selector machinery is in the parent directory.

Build and audit from the repository root:

```sh
dune build @theories/Interpretation_of_R/relational/audit
```

See the [shared infrastructure](../README.md) and
[repository overview](../../../README.md). Physical paths now begin with
`theories/`; the Rocq import namespace above is unchanged.

The [relational](../../OrderedSemiring/README.md) and [functional](../../OrderedSemiringFunctional/README.md) ordered-semiring developments also use this library.
