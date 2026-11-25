# Scoped traversal and substituted occurrence coverage

Step 2 remains open. These results remove the independently supplied trace
and successful-focus premises for query traversals that actually execute.
They do not yet prove that every call of the original producer is represented
by such a traversal, or provide independent internal rank coherence or EA
deduction data.

`CertificateTermFocus` proves exact agreement between syntax traversal and
main-certificate focus on accepted original certificates. Every reachable
subject occurrence has an accepted certificate in the context computed by
the syntax, including annotations and binder bodies.

`ScopedTermZipper` represents scoped occurrences, preserving all siblings and
annotations. Its executable lifting turns a local original StepCode into one
whole-term StepCode and then a parallel instruction, with exact endpoints.
Actual context plus local-term mass is bounded by whole-root mass.

`WeakHeadStepExecution` extracts the literal step of the unchanged positive
certificate's witness_target operation. Its work is bounded by source-term
nodes; ignored normalization payloads are not traversed. No typing or
normalization premise is needed for exactness.

`ScopedQueryMoves` implements descent and expansion. Expansion uses the existing
costed endpoint worker, so beta-target substitution is included. The initial
warm prototype omitted that charge; it was corrected before acceptance.
At root-node bound M, expansion work is at most 2+M+8*(M+1)^4*M.

`ScopedQueryExecution` constructs a list of whole-root steps while executing
descent/expansion actions. It proves exact original small-step and parallel
trace validity. The source profile, not an extra trace-length premise, bounds
the number of resulting steps. Descent increases the retained occurrence depth
by one; expansion preserves it. Hence the number of actions plus initial
depth equals the number of emitted steps plus final depth. A successful chain
therefore has at most H+M actions, with no extra action-count premise.
Traversal work, including failure branches and beta substitution, is bounded
by (number of actions+1)*(expansion_charge(M)+2).

`BinaryTraversalQueries` supplies actual root traces and successful focuses to
the previously checked binary query theorem. Complete answer codes and
transport/filling/query work retain tower(8*(L+1)^3+700,2). `ScopedQueryCosts`
counts the actual StepCode-to-parallel worker and the whole emitted trace. An
accumulator computes the final address in linear depth, with exact agreement
to the original address. `BinaryTraversalQueries.run` composes these workers
with traversal and query execution; its complete counted work and answer code
are bounded by tower(8*(L+1)^3+900,2), with supplied/small corollaries. The
successful traversal premise remains, but its action count, accepted trace
and successful focus are all derived. This is a per-query bound, not a
whole-producer runtime theorem.

`SubstitutedTermZipper` maps occurrences through original capture-avoiding
replacement, using transpose at every binder, and composes their contexts.
`SubstitutionQueryPaths` proves an actual execution equation: contracting beta
and then following the old address reaches the substituted occurrence, even
under nested binders. The algorithm substitutes the whole beta body once and
follows the resulting syntax. Mapped zippers are proof metadata, not an
additional runtime construction to be silently left uncosted.

`ScopedQueryNaturality` proves that the same successful raw traversal executes
after arbitrary capture-avoiding replacement and after embedding in an outer
term. Beta followed by a body traversal reaches its exact substituted focus.
No typing, normalization success or coherence premise is used by this
simulation. It covers expansions as well as static addresses under binders.

Next connect the original producer's recursive calls and callbacks to these
paths. Keep both pre-substitution and post-substitution roots; independent
branches may use different reducts of the same source. Retained context
declarations and classifier projections also need coverage. The normalized
typing route proves qualitative coherence independently of original type
stability, but its complete internal witness bound remains open. Native
profile proofs cannot be inserted as assumptions in an EA deduction.

The source, PTS, original workers/checkers, A/C/J and requested endpoint are
unchanged. No axiom, admitted proof, unsafe check or semantic admission premise
is added. Fresh acceptance is recorded separately in CHECKS.md.
