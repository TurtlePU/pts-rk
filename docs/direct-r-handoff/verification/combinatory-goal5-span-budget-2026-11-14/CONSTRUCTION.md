# Stage 2: retained spans and a failed classifier invariant

Stage 2 is **not complete**. The proposed invariant based only on retained
parallel height fails at the actual classifier reconstruction. The failure is
proved for an unbounded family of accepted closed original certificates,
including a lower bound on the actual outputs. It is not merely a loose upper
estimate. This is the stopping blocker for the present attempt, not a proof
that internal consistency or the EA route is unattainable.

The original checker, typing rules, producer, A, C and specified J are
unchanged. No EA bounded-soundness or cut-sentence deduction is asserted.
[Verification](CHECKS.md).

## The bound that does compose

`CertificateSpanBudget.supported p R` annotates the original raw certificate;
it is not a new typing judgment. At a conversion from A to B it requires a
k-round common-reduct span, a term premise supported at R-k and the written
classifier premise supported at R. Other binary rules take the maximum of
their premise budgets. Acceptance remains the original `check G p = true`.

The module proves initial support for every accepted certificate, preservation
under renaming, additive support under simultaneous substitution, and exact
budget splitting when peeling conversion wrappers. In particular,

    supported p R, all substituted certificates supported at Q
      => supported (replace_certificate p s qs) (R+Q).

`CertificateBoundedUniqueness.uniqueness` proves that two accepted certificates
for the same literal subject, supported at R and S, have types connected by a
span of height R+S. The proof uses product projection directly on retained
spans. It never re-counts an expanded equality tree. The estimate is independent
of the subject's size and closes the repeated-projection problem for this
type-comparison operation. It does not bound subject reduction or the whole
producer's typing argument.

## A concrete obstruction at classifier reconstruction

`CertificateClassifierErasure.execute` implements the data operations of the
existing `CertificateClassifier.reconstruct`, without evaluating its dependent
proof fields. `reconstruct_erases` proves equality of both the returned grade
and the entire raw classifier certificate on every accepted input with the
original context packet. The worker is not a replacement checker and is not
claimed correct on malformed inputs. Pointwise environment agreement avoids
adding a function-extensionality premise.

`CertificateBudgetObstruction.closed_example k` alternates declarations of

    U = U_0,             D = (lambda z : U. z) U.

Its nested lets pass the selected type variable between U and D using original
one-step beta conversion. The innermost term is the identity at that selected
type; the outermost argument closes the term. For every k the module proves:

- the original closed checker accepts the certificate;
- every literal certificate rank is zero;
- the input is supported at budget one;
- its type is the fixed product `Pi U U`;
- the actual reconstructed classifier, if supported at R, satisfies k <= R.

The last claim follows from an exact description of the actual classifier
output. It contains conversion chains assembled by successive substitutions.
Each change between the syntactically distinct U and D costs at least one
parallel round in `supported`: a zero-round span would imply literal equality.
`support_floor` gives a computable lower bound, and `casts_floor` proves its
growth for every k. `classifier_output_shape` connects the chain to the actual
reconstruction through the proved erasure theorem.

Thus `no_uniform_classifier_budget` proves, for every proposed fixed R, the
existence of an accepted closed p with literal rank zero and support one such
that the actual reconstruction is not supported at R. Increasing the fixed
radius, even as a function of the input's literal rank, cannot repair this
invariant. Choosing different short spans for the same raw output cannot
remove its sequence of nontrivial conversion nodes.

## What the obstruction does not prove

The parameter k increases source depth. This family does **not** refute a
bound depending on original source size, the supplied-tower comparison, or
bounded EA soundness. The lower-bound theorem concerns the general original
certificate interface used by the current reconstruction. It does not assert
a lower bound on every possible algorithm or on every full-source compilation.

Indeed, `short_classifier_checked` supplies one constant certificate for the
type of every example, accepted at U_1 and supported at zero. The obstruction
belongs to this reconstruction together with the proposed invariant, not to
the existence of small classifier witnesses. This distinction is checked,
not inferred from a finite sample.

## Revised mathematical gate

Keep the additive substitution and uniqueness bounds. Before adding generic
EA coding, do one of the following and prove its bound in the original binary
input length L:

1. Track classifier/substitution depth and source provenance together with
   retained spans, and prove that classifier reconstruction and subject
   reduction preserve the resulting joint bound throughout the actual
   producer. The family above forces this measure to account for accumulated
   substitutions even at fixed literal rank and initial span budget.
2. Change the classifier construction to compress or share the accumulated
   conversions, prove original-checker correctness, and bound all resulting
   data and construction work. The constant classifiers above show why a
   different construction is a meaningful option; they do not supply the
   general compression theorem.

Neither repair has yet been proved. An estimate in the expanded certificate's
mass alone is still insufficient as the next tower height. The current native
producer/resource bounds and standard-model soundness do not supply this
missing internal argument.

After that gate, construct actual bounded induction deductions in the
independent EA calculus for all source/checker and worker cases and Bottom
separation. Derive the supplied-tower soundness statement and the exact
`C^(2S)`, with every trace variable relativized. That remains stage 2's exit.
First-order H transfer, the specified J term and Hilbert/MM0 export remain
later stages. The research note/PDF are unchanged in this code-only attempt.
