# Reassessment: close bounded transport before extending EA infrastructure

Stage 1 and goal 4 remain complete. Stage 2 and the internal-consistency goal
remain open. Keep the EA → first-order H → specified J route. The last result
refutes an optional invariant; it does not establish a blocker to this route.
This review changes the next work contract, not the endpoint or completion
criteria. No new proof theorem is asserted here.

## What the classifier counterexample does and does not establish

[CertificateBudgetObstruction.no_uniform_classifier_budget](../../../../theories/self_consistency/CertificateBudgetObstruction.v)
rules out bounding the existing reconstruction's output support using only a
fixed input support and literal rank. Its rank-zero, support-one inputs have
growing depth. Every example also has a constant alternative classifier.
The result does not rule out a bound in original source length, a different
construction, or a bound restricted to the full-source compiler's reachable
outputs. Membership of the entire counterexample family in that image has
not been established. [Checked construction and scope](../combinatory-goal5-span-budget-2026-11-14/CONSTRUCTION.md).

In particular, failure of the fixed-radius invariant is not a reason to stop
trying to close Stage 2's actual source-dependent bound. Nor would an oversized
upper-bound recurrence prove that the actual execution needs that much space.
Keep an algorithmic lower bound, a failed estimate, and a missing proof distinct.

## A concrete local bound to prove

Let h(p) be raw typing-tree height: zero at Sort/Variable, and one plus the
maximum of the two premise heights at every other constructor, including
Conversion. Term fields and equality trees need separate size measures.
Inspection of [the exact raw classifier worker](../../../../theories/self_consistency/CertificateClassifierErasure.v)
suggests the following lemma:

```
supported p R
forall i, supported (snd (H i)) Q
R <= Q
---------------------------------------------------------------
supported (snd (execute p G H)) (Q + R*h(p))
```

This is a proposed lemma with a structural proof argument, **not yet a
kernel-checked result**. The cases are small:

- Sort/Product return a sort certificate; Variable returns H(i).
- Conversion returns its written classifier premise, already supported at R.
- Lambda extends H by a renamed domain certificate supported at R <= Q,
  recurses on the body, and combines the two supports by maximum.
- Application extracts the classifier's product premises, which cannot
  increase support, and substitutes the argument certificate. The proved
  `replaced_supported` adds at most R. The extra application level in h pays
  for that addition.

Taking Q = max(R, Q0) handles an initial environment bound Q0. In the empty
context this gives R*(h(p)+1). This explains why the growing counterexample
is compatible with a useful local bound. The result would bound support only:
it would not bound certificate mass, encoded witnesses, iteration, or EA proofs.

## The next work contract: compose the bound on actual producer inputs

Treat local classifier bounds, typed transport and their resource recurrence
as one task. Do not turn the local lemma into another claimed completion of
Stage 2. The contract is bounded replacements for
[CertificateRankTransport](../../../../theories/self_consistency/CertificateRankTransport.v)'s
three obligations (`selected_classifier_grade`, `application_classifier_bound`,
`lambda_inputs_bounded`) and the reduction/substitution steps that call them.

The quantitative theorem may be restricted to certificates compiled from
arbitrary accepted full T^e proofs and all states reachable in the producer.
Such a restriction needs a proved initialization and closure theorem; it must
not add an admission premise to A or assume successful normalization.
There is no need to bound every possible raw-certificate transformation if
the smaller interface covers every accepted original source proof.

Start from [ExplicitCertificateCompiler.compile_typing / compile_equal](../../../../theories/self_consistency/ExplicitCertificateCompiler.v):
they already return context, term/type classifier and typed-equality packets.
Retain useful classifiers and short conversion spans through the operations
instead of discarding them and repeatedly reconstructing them from expanded
trees. Metadata must be constructed from the source and checked against the
original judgments. A root packet alone is not enough: substitution, binder
transport and product projection must also preserve the required information.
Caching does not by itself prove grade coherence or control witness size.

Use the existing reconstruction's depth bound where it composes. If it does
not, first repair the producer's use of these packets; do not begin a general
shortest-classifier search or normalize types to justify the normalization
argument. Generic parallel subject reduction remains useful infrastructure,
but only its needed instances have to be costed for this route.

The decisive test is one dependent beta step, including annotation conversion,
product projection, body/argument substitution and the next classifier use,
followed by composition over the complete reachable call sequence. The existing
[path_preserves](../../../../theories/self_consistency/CertificateSubjectReduction.v)
iterates on transformed certificates and invokes classification again. Bounding
each invocation in its current input size does not bound the sequence in the
original binary length L.

Keep three quantities separate: original source length/depth; retained span
heights; and expanded term, certificate and trace sizes. Track bounds on the
actual codes and bounded loops needed by the EA argument as well. In
particular, feeding a tower-sized intermediate mass into the *height* of the
next tower does not give the required supplied-tower comparison. The original
length must control the complete recurrence.

**Exit of this mathematical gate:** actual witnesses for all required
transports, with their code and operation bounds expressed in original L and
proved to fit the supplied tower. A fixed polynomial tower height is a useful
sufficient target, not an extra theorem requirement. More generally an explicit
height H(L) must eventually fit floor(p/2) for the original binary proof code p,
with the fixed small inputs handled separately. The accepted
`19*(L+1)^3+151` bound covers translation and the producer's recorded resources;
it does not yet include these new typing witnesses. Its constants may grow.

If a recurrence fails this comparison, identify the precise operation and
whether the failure belongs to the estimate or the construction. Reassess that
operation before adding more arithmetic coding. No general infeasibility of
the internal-consistency target has been proved.

## Remaining stages and their completion criteria

1. **Stage 2a: close the quantitative transport contract above.** The local
   depth lemma, source initialization and repeated transport belong to this
   single gate. Existing qualitative certificates are retained.
2. **Stage 2b: construct EA bounded soundness and the exact cut deduction.**
   Use the fixed 81-clause trace and all sixteen source rules, internalize the
   needed worker/transport invariants by bounded induction, and derive terminal
   Bottom exclusion. Account for bounded witnesses and operation traces; a
   separate bit-machine complexity theorem is not a new exit requirement.
   Produce actual `ElementaryArithmetic.derives []` data for bounded soundness
   under a supplied tower and for the literal C^(2S), relativizing every
   quantified checker-trace variable. Standard-natural resource and correctness
   theorems cannot be used as assumptions in that deduction. Stage 2 is complete
   only here.
3. **Stage 3: transfer and implement the specified J.** For predicate-only
   Pi1 C, [Pakhomov's Corollary 5.3](https://arxiv.org/pdf/1907.00877v2)
   transfers an EA proof of C^(2S) to an H proof of NAT(C). Construct/check the
   proof transfer and the specified H_<omega → R → WF → PTS composite, with
   its formula translation, axiom realizations and deduction preservation.
   The exit remains an actual original annotated term `c : J(NAT(C))`.
4. **Stage 4: export and audit that term.** Use the finished goal-4
   correspondence for Hilbert/MM0; check the exact result, dependency closure,
   kernel and pristine assumptions. Streamline the note and assess the Agda
   presentation once the final construction is stable.

Stage 3 is a second substantial obligation, not routine export after EA.
Audit its interface before committing to a large EA implementation: fix the
literal formula/domain translation and the required proof transformation,
independently of C. The checked
[Theorem7.effective_deduction](../../../../theories/Interpretation_of_R/functional/DirectRTheorem7.v)
realizes deductions of functional R; it is not already the specified H/R/WF
composite. Any use of that implementation as an interpretation leg needs a
justified comparison. This early interface audit does not make the native
K(C) → J(NAT(C)) comparison a prerequisite of the arithmetic route.

The direct native alternative still lacks uniform source admission and that
comparison. Its conditional histories and finite-fragment results remain
useful, but the classifier counterexample gives no reason to switch routes or
to restore TyExact, local finite satisfiability, or the separate BZC reduction
as prerequisites.

## Evidence for this review

This is a source and documentation review. The local depth bound and complete
resource recurrence above are proposed work, not new accepted theorems. The
last proof acceptance remains the [14 November audit](../combinatory-goal5-span-budget-2026-11-14/CHECKS.md).
[Review checks](CHECKS.md) record source preservation and document validation.
