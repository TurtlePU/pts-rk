# The exact target comparison is still missing

The requested endpoint remains `c : J(NAT(C))`, with all proof and checker-trace
variables quantified. The source checker now has a concrete definition; neither
`A(p,w)` as a bounded arithmetic formula nor the literal composite `J` has a
Rocq definition in this development. A Boolean predicate on Rocq naturals is
not already an object-language arithmetic formula.

The supplied manuscript fixes `J` by citing interpretations
`H_<omega -> R -> WF -> PTS-rk` (label `eq:internal-target`). The implemented
`Interpretation_of_R.functional.Theorem7` supplies an independently verified
`R -> PTS-rk` interpretation, not the entire specified composite.

The cited `H_<omega -> R` theorem needs particular care. Pakhomov's
[Appendix A](https://arxiv.org/pdf/1907.00877v2) invokes Visser's general
interpretability theorem. In [Visser's preprint, Theorem 5.1, pp. 8–11](/Users/akuklev/Downloads/preprint279.pdf),
the construction first works in an interpretation of `R*`. It splits on
successor closure of a definable class. One branch selects an internally finite
model of a sufficiently large fragment. The other interprets `Q` and uses a
Henkin–Feferman construction, with further definable cuts. The two branches
are combined into one interpretation. Its predicates include coded satisfaction.

Thus the cited theorem does **not** identify interpreted finite ordinals with
the native supplied-tower domain. This is a missing construction and comparison
theorem, not merely an omitted name for the existing arithmetic carrier.

There is a concrete obstruction to the naive identity comparison. Even in a
selected finite model, an ordinal's domain index is not its ordinal value.
Relabeling a two-element model can exchange the indices of the empty ordinal
and its successor while preserving every set-theoretic statement. Interpreted
zero then has index one. Reusing the ambient arithmetic predicates on these
indices would already give the wrong zero relation. A decoder with proved
domain and primitive-relation transport is required. In the Henkin branch,
agreement on standard numerals likewise supplies no theorem about all admitted
elements. This example refutes only identity reuse; it does not rule out a
different decoder or an internal consistency proof.

The direct route consequently still needs explicit formulas for the chosen
interpretation, a literal `K(C)`, and a well-typed one-way comparison
`K(C) -> J(NAT(C))`. Its counterexample transport must cover the actual domains
and every trace variable. There is currently no such native comparison to rank
check. The supplied tower's standard arithmetic agreement does not fill this gap.

The EA-to-H alternative avoids a direct comparison with that native carrier,
but still needs an explicit EA bounded-soundness derivation and an implemented
translation of the resulting H deduction. Citing the transfer theorem does not
construct the requested checked PTS term. Stage 1 cannot be marked complete on
the present evidence; the target is not proved unattainable.
