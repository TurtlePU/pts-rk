# Positive certificate source review

All six intended modules pass this source review. The separate
[fresh gate](acceptance/final.json) now passes 107 public reports (135 total),
36 sources/37 objects, complete recursive checking and exact pristine
comparison. Focused compilation remains feedback evidence. No source changed
during this review.

| Module (`PositiveNormalization` prefix) | Reviewed SHA-256 |
| --- | --- |
| Certificates | `60a61c3deab6ef5fd7854a507ddd1f7db95b6dae3a49030947e9f61b1f0a7f82` |
| Stratified | `3de5613c616f2b8b73098d5b2f554c3d3ef463d6361b50b6544c86f17018d3cf` |
| SourceCoverage | `19933bdfb4819fa4d8413390d4a8c3cd20bb14af66a85d4c93e9037bdfcacde7` |
| Evaluation | `334f1574baa788d425d78c7a353fcfea2ce3ae4425f22f117b5a36a1f93d22c2` |
| Serialization | `b2c1e8349bc6a859bf05280c5ab67fa71c9819a305fb53470a7e72114a0cd61a` |
| SourceInterface | `59fa2d9dc14839a6c0a7c893268a9f0471a3081627db29db33181548e0bbdc9c` |

The finite certificate syntax stores constructor data and child trees, with no
typing or normalization proof fields. Its checker retains original product
fields and lambda annotations. Expansion computes the literal original
substitution target and function-spine wrappers. Mutual checker soundness
uses the original positive `SN`/`SNx`/`WHR_SN` constructors; renaming preserves
the same tree.

`Stratified.workers` is an actual natural-number recursion. Its application
worker at `S r` uses the preceding substitution worker; its substitution worker
uses current-stage application. The temporary correctness hypotheses of the
two helper theorems are discharged by `workers_correct`. No callback law is
left in `apply_at_succeeds` or `substitute_at_succeeds`. The stronger atomic
case retains a bound on the **original classifier**. Original regularity,
substitution, product inversion and conversion stability justify both the
current-stage application call and the strictly lower lambda-body stage.
All binder cutoffs, open contexts and literal annotations are covered.

`SourceCoverage.produce` recurses on the original six-rule finite certificate.
Its application stage is computed from context/type literals and syntax size;
no existential formation proof is extracted into executable data. The
`SortBounds.typed_sort_rank_bound` proof chain uses original confluence,
preservation, substitution and typing uniqueness, without normalization.
`CertificateAdequacy.certificate_sound` is a structural six-rule soundness
proof. Conversion reuses the subject's generated evidence; arbitrary untyped
equality detours are not themselves normalized. `produce_succeeds` constructs
accepted output for every accepted certificate in a well-formed context.

`Evaluation` follows actual `RkEval.head_step` successors and proves actual
weak-head completion with fuel equal to the certificate's expansion-spine
length. This is not a time or source-size bound. `Serialization` gives
finite-alphabet round trips and a scoped Boolean relation on supplied evidence;
it does not decide normalization of a bare term.

`SourceInterface.raw_source_admission` starts from the existing packed raw
checker, derives context well-formedness, and proves that the actual raw
producer returns an accepted encoded positive certificate for the decoded
subject. No positive certificate or successful history is added to the source
input. `positive_bottom_absent` renames a produced certificate to the fresh
variable context and constructs the **actual typed Bottom probe** by rank-one
application. The earlier type-sensitive head separation then gives
`source_bottom_rejected` and `raw_bottom_rejected` for the existing closed
Bottom checkers. The identity's different classifier cannot enter that proof.

No new proof invokes `Ranks.AL_holds`, `Ranks.main_lemma`,
`Ranks.strong_normalization`, or another final normalization/consistency
theorem to supply evidence. `Ranks` is imported for the original signature and
instances; the dependency arguments used here precede its final normalization
result. No source axiom, admission or disabled check was introduced. This
statement records proof-source inspection, not a substitute for fresh checking.

The result is external source admission and external Bottom rejection for the
existing exact checker. There is no proved uniform source-size, output-size or
runtime bound. A total fixed-rank productive normalizer on all standard source
codes is not supplied; external termination must not silently become that
native specification. The proposed next interface is a resource-bounded native
relation with explicit original context/classifier and terminal laws. Its
internal sufficient-witness admission on the required finite-ordinal domain,
exact typed-equality trace comparison, resource elimination and final closed
consistency inhabitant remain open. The earlier encoding-sensitive
fixed-program obstruction is not overturned. The prior resource classifier
system is not the output format of this producer. Goal 4 is unchanged; goal 5
is not complete.

[Construction and remaining dependencies](CONSTRUCTION.md);
[proposed note wording](NOTE-DRAFT.md).
