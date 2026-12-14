# Fresh verification: dependent substitution readback

**Step 2 remains open.** [Construction and limits](CONSTRUCTION.md).

| Fresh stage | Exit | Wall seconds |
| --- | ---: | ---: |
| [fresh](acceptance/fresh.command.json) | 0 | 14.638952 |
| [kernel](acceptance/kernel.command.json) | 0 | 11.746534 |
| [pristine-build](acceptance/pristine-build.command.json) | 0 | 3.167316 |
| [pristine-kernel](acceptance/pristine-kernel.command.json) | 0 | 6.250904 |

Fresh source-only acceptance covers 67 explicit declarations / 165 closed reports, 48 sources / 49 objects. All four completions were retrieved. Recursive VM assumptions exactly match freshly built pristine upstream: inherited dependent functional extensionality, predicative Set, no unsafe fixpoints, assumed positivity or type-in-type. All explicitly audited declarations are closed. This is focused closure acceptance, not complete repository CI.

The [feedback index](feedback-index.json) retains 6 checks, exit counts {'0': 6}, with source versions, dependency closure, commands, logs and exact tool receipts. Launch, process completion and retrieval are separate events; reasoning gaps are not compiler runtime.

All 2,586 other prior proofs and Git HEAD/index/staged bytes are preserved. Four auxiliary files introduced during this active task were deliberately revised; [before/after hashes](acceptance/final.json) and [revision rationale](support/auxiliary-revisions.json) identify them. One added module gives 2,591 proof files. The unchanged views are rechecked against the revised judgment. Original PTS, source/checker, producer, A/C/J, CI and note/PDF are unchanged. No commit/push or active checker at finalization.

Next construct normal-form substitution and preservation, original strong admission and all-source coverage, close source bounds and construct actual EA deductions. This checkpoint is not the step-2 endpoint.
