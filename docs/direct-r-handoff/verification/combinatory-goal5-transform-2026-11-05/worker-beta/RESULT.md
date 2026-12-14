# Computed root-beta worker wrapper

Focused check06 passed in 1.559369s with seven own closed assumption reports.
The exact live/source/object input hashes match; all 1779 earlier proof sources
remain unchanged. This is focused feedback, not the separately owned fresh audit.

`accepted_contract_beta` starts from an arbitrary accepted raw certificate for
an original annotated root redex. It proves that the actual pure `contract_beta`
computation returns a proof accepted at the original substituted subject and
the same literal resource classifier, with an explicit context permutation.
The input proof stream is parsed literally; no target proof is chosen using
`infer_complete`, no target acceptance is tested, and no target premise is added.

Regressions cover missing/unused/malformed streams and root/list shapes,
unsupported product bodies, no recursion into replacement proofs, erasing
argument lists, function-first repeated arguments, distinct accepted proofs of
the same argument/result at equal-label slots, actual rejection revival, and
the three-proof/four-source-site annotated binder example.

There is no native PTS program, rejection-preservation, arbitrary enclosing-
binder preservation, complexity, normalization or consistency claim.

Checks01–03 retain their actual failures: a historical pre-fix Splice dependency,
the missing explicit StructuralCodes import, and a surplus tactic-branch list.
Checks04–05 used the owner's accepted short Transform core while its proof-only
extension was developed; check06 rechecked against the complete accepted worker.
No dependency source was edited here. Exact per-stage inputs, commands, versions,
process completion and tool retrieval records are retained.

Source/script versions are content-addressed once, with canonical references
to earlier acceptance and peer archives. `source-map.json` resolves every stage
input. No compiled cache is archived and no configuration is named dune-project.
The driver build.log is omitted because its exact bytes are contained in each
retained check.log; its command/start/end/exit/elapsed metadata is retained.
