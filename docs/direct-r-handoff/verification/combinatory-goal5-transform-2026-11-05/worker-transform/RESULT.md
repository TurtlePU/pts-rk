# Pure occurrence-proof transformation — focused acceptance

`ResourceSubstitutionTransform.walk_subst_at` is accepted in check12: exit0,
1.173793s, four explicit reports CLOSED. All12 feedback results were retrieved;
no owned process remains. The first cold core check01 took52.005s. Failures02–05
and07–11 are retained; check06 accepted the syntax/push helpers. Failure02 was
an earlier root-owned Splice dependency; later failures were ordinary proof
elaboration/rewriting fixes. No limits were raised and no premise was weakened.

The computation `walk` and its proof-list callback are structural and pure:
no `infer`/`analyse` calls, no recursion into replacement proofs. The theorem
quantifies arbitrary cutoff and untouched suffix; it identifies the literal
computed certificate, exact consumed expected-type/proof pairs, original
`subst_at` acceptance at the same classifier, and the ordered context splice.
Annotations are substituted by the original source operation; the auxiliary
resource checker continues to ignore them. Source and independent replacement
acceptance are premises; target acceptance is constructed, not tested or assumed.
No `infer_complete` is used to replace the computed output by an existential one.

Only this new module is owned here. Root owns Splice and goal2 owns ComputedBeta.
All1779 prior proof sources match the recorded root baseline. The final snapshot
has41 other source inputs and38 compiled project sources, each matching live
bytes. This is focused feedback, not a fresh recursive kernel/pristine audit.
Known namespace remapping warnings originate from the minimal focused Dune
layout; no source warning or new assumption was reported.

Canonical accepted source:
`sources/5113b277315edbe55acb2116856a8321cf679cdcd281f0dce75f8421b18f27bb/ResourceSubstitutionTransform.v`.
Each changed source version is stored once by content hash. Per-stage command,
input hashes, exact output, completion/result and retrieval recording are under
`checks/`. `driver-metadata/` preserves the pinned inner Dune argv and timestamps;
its build output is already retained within each stage output.log. No compiled
cache is archived. Historical paths in commands are not rewritten.
