# Standard native list and selected-argument realization

Root-owned ListsRealization check04 passed15.387s (one own closed report);
ArgumentsRealization check08 passed43.013s (three own closed reports).
These construct actual native witnesses for arbitrary lists/slots, including
literal repeated labels and opaque replacement proofs. The argument driver
retains exact output/log/suffix agreement with the external walk_list.
This is focused incremental evidence; the independently sealed fresh audit
is separate. No native Analysis/forward-validity or general traversal claim.

All checks01–08 and retrieval records are retained. Failure01 was the Lists
pick-annotation dependency;02 list-parser congruence;03 redundant lift rewrite;
05 SelectedRealization's fin_number rewrite;06 redundant induction-hypothesis
bullet after auto;
07 walk-expression rewrite.04 and08 are the exact accepted source versions.
No checker was launched or rerun while creating this archive.

All owned source versions use sources/<SHA>/<Module>.v.snapshot. Existing
old and peer source versions are verified canonical references. Exact runner
versions, commands/environments, process timings/results/retrievals, logs and
per-stage .v input hashes are retained. Driver build.log is omitted only after
verifying that its exact bytes occur in the retained stage output.log; its
other exact metadata is copied and driver-map.json records association.

Historical per-stage Dune configurations were NOT hashed by the original
runner and are NOT reconstructed or presented as verified historical files.
current-config.json records the actual workspace/tool configurations observed
after all checks, with an explicit limited scope. The retained deterministic
runner describes how configurations were produced, but this is not an original
per-stage configuration-hash claim. No results/timestamps are reconstructed.
No caches or literal nested file named dune-project are archived.
