# Draft scoped concurrency reconciliation

The full source-only build and recursive VM replay succeeded. The original
kernel run wrapper correctly failed its global preservation postcheck because
one unrelated protected file, InternalReplacement.v, was concurrently edited.
Its original result, failed official retrieval, tool-level observation, old
sealed runner and all stage logs remain unchanged. This runner does not restore
that file, accept its new proof, or claim all 1,808 prior files stayed unchanged.

Only that path is observed outside scope. Its baseline must still equal HEAD
and index; HEAD/index/staged are unchanged, and excluding exactly that path
must recover the original tracked-proof-diff hash. All other 1,807 prior files,
all four candidates, the exact 69-source compiled/import closure, all 70 objects,
160 public CLOSED reports, 317 total reports, registration and complete fresh
pristine inventory remain mandatory checks. The edited path is absent from
every actual input/import/compiled set. No kernel check is skipped or inferred.

`reconcile.py --review` records draft read-only verification only. Finalization
and archival require root's bound authorization and independent review, with
an immutable runner manifest. `final.json` will state original global
preservation false and explicit scoped reconciliation, not rewrite old results.
The outside file's later bytes are merely point-in-time observations. No new
proof build or kernel replay is needed for an unchanged actual source closure.
