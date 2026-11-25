# Why these capabilities remain necessary for this route

The chosen consistency route needs both annotated source substitution and
certificate-stream traversal. They need not be separate steps or modules: one
joint construction could implement both. The split isolates a reusable source
operation from the resource checker’s occurrence bookkeeping; it is an
engineering choice, not a proof that every consistency argument must follow
this architecture.

Annotated substitution is needed because the source of a beta step changes
through products and lambda annotations as well as computational occurrences.
The external resource worker deliberately ignores annotations and rejects
products. Its proof-stream transformation therefore cannot supply the complete
original source transformation. The new C1 graph handles all five original
syntax constructors, with separate selected and unselected variable clauses.
Under a binder, it transforms the annotation at the current cutoff and the
body at its successor, using a genuine zero-cutoff lift of the replacement.
Selected replacement syntax is returned unchanged, rather than traversed again.

There is substantial existing work to reuse. `InternalReplacement` already
constructs annotated replacement and native output scope on the older carrier.
The concurrent self-interpreter implementation `RawCertificateOperations`
defines a pullback along the actual C1-to-old-carrier `down` program and proposes
standard realization witnesses. Its relevant compiled objects have not been
accepted in this gate; these sources supply neither verification evidence nor
dependencies here. That interface supplies no inverse to `down`, generation of
a C1 output, or a C1 output-producing fold. Thus the pullback alone would not
close this gate even after verification. The new resource modules reuse the
existing index and source lift operations directly; they do not import the
self-interpreter library or introduce a library cycle.

For standard scope, generalizing the old replacement interface to every cutoff
would duplicate work without strengthening the conclusion. The existing native
`ScopeRealization.scope_witness` at the original `subst_at` result can instead
be transported through the actual output fold’s proved beta agreement and
`down_quote_beta`. This gives an original-PTS scope inhabitant whose classifier
mentions the computed native output. It assumes no target scope witness. Its
scope is nevertheless standard-input construction, not a uniform native
scope-preservation function for arbitrary inhabitants of the new graph.

This keeps the [prior step-1 contract](../combinatory-goal5-unselected-2026-11-05/NEXT.md):
it requests standard coverage starting at `v = lift_term k u`, exact original
`subst_at`, and scope as a separate invariant with genuine original bounds.
The scoped original inputs construct both scope witnesses; the output witness
is typed at the computed native result. No assumption or external-only scope
fact replaces that native witness. The prior contract did not require an
arbitrary-inhabitant scope transformer, and it explicitly excluded arbitrary
Church reconstruction claims.

Completing this gate means checking the independent graph and constructors,
derived source/output generation, actual output extraction, all-term standard
coverage, exact original annotated substitution, and scope at the computed
standard output. These statements do not assert a total native parser or output
producer on arbitrary C1 inputs, arbitrary-inhabitant reconstruction, resource
Analysis/Valid transport, or internal consistency. Focused and fresh acceptance
remain separate evidence obligations, recorded in this archive’s command log.

Traversal must subsequently thread the literal proof stream, consumed log and
suffix through function-first application and repeated argument occurrences.
Its semantic invariant must construct target Analysis and forward the same
low-rank Valid predicate from independently compatible input evidence. The
current U4 motive and full consumer type rank15 do not authorize elimination
into arbitrary higher-rank semantics. The next encoding must check its actual
motive and complete ranks, including any stored lift chains. Standard scope,
generation and Boolean canonicity alone do not prove accepted-source comparison
truth, general rejection preservation, or preservation under arbitrary enclosing
binders. Finite schedules, original-PTS adequacy, Bottom separation and uniform
internal soundness remain later obligations.
