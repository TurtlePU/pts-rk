# Fresh verification: hereditary substitution and raw preservation

**Step 2 remains open.** [Construction and limits](CONSTRUCTION.md).

| Fresh stage | Exit | Wall seconds |
| --- | ---: | ---: |
| [fresh](acceptance/fresh.command.json) | 0 | 20.468634 |
| [kernel](acceptance/kernel.command.json) | 0 | 12.002986 |
| [pristine-build](acceptance/pristine-build.command.json) | 0 | 3.375415 |
| [pristine-kernel](acceptance/pristine-kernel.command.json) | 0 | 6.330547 |

Fresh source-only acceptance covers 100 explicit declarations / 228 closed reports, 53 sources / 54 objects. All four completions were retrieved. Recursive VM assumptions exactly match freshly built pristine upstream: inherited dependent functional extensionality, predicative Set, no unsafe fixpoints, assumed positivity or type-in-type. All explicitly audited declarations are closed. This is focused closure acceptance, not complete repository CI.

The [feedback index](feedback-index.json) retains 29 checks, exit counts {'0': 14, '1': 15}, with source versions, dependency closure, commands, logs and exact tool receipts. Launch, process completion and retrieval are separate events; reasoning gaps are not compiler runtime.

All 2,586 other prior proofs and Git HEAD/index/staged bytes are preserved. Five auxiliary files introduced during this active task were deliberately revised; [before/after hashes](acceptance/final.json) and [revision rationale](support/auxiliary-revisions.json) identify them. Four added modules give 2,595 proof files. Views are revised to match the auxiliary fields. Original PTS, source/checker, producer, A/C/J, CI and note/PDF are unchanged. No commit/push or active checker at finalization.

Next prove original strong admission and all-source coverage, close source bounds and construct actual EA deductions. This checkpoint is not the step-2 endpoint.
