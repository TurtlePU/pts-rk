# Fresh verification: all sixteen source rules

**Step 2 remains open.** [Construction and limits](CONSTRUCTION.md).

| Fresh stage | Exit | Wall seconds |
| --- | ---: | ---: |
| [fresh](acceptance/fresh.command.json) | 0 | 58.769220 |
| [kernel](acceptance/kernel.command.json) | 0 | 12.539159 |
| [pristine-build](acceptance/pristine-build.command.json) | 0 | 3.267721 |
| [pristine-kernel](acceptance/pristine-kernel.command.json) | 0 | 6.537580 |

Fresh source-only acceptance covers 68 explicit declarations / 272 closed reports, 78 sources / 79 objects. All four completions were retrieved. Recursive VM assumptions exactly match freshly built pristine upstream: inherited dependent functional extensionality, predicative Set, no unsafe fixpoints, assumed positivity or type-in-type. All explicitly audited declarations are closed. This is focused closure acceptance, not complete repository CI.

The [feedback index](feedback-index.json) retains 12 checks, exit counts {'1': 7, '0': 5}, with source versions, dependency closure, commands, logs and exact tool receipts. Launch, process completion and retrieval are separate events; reasoning gaps are not compiler runtime.

All 2,598 prior proof files and Git HEAD/index/staged bytes are preserved; five additions give 2,603. The original strong workers/checkers, source, PTS, A/C/J, CI and note/PDF are unchanged. No commit/push or active checker at finalization.

Preparation completed and was retrieved before build launch. An attempted kernel launch before fresh-build completion was rejected by the driver precondition; no kernel process ran on that attempt. The successful kernel stage followed retrieval of the successful fresh build. See acceptance/kernel-precondition-failure.md. Snapshot and pristine hashes were checked at every stage.

All auxiliary fields are now constructed from the sixteen original source rules. Next close the original-source witness/operation bounds and construct actual EA deductions. This checkpoint is not the step-2 endpoint.
