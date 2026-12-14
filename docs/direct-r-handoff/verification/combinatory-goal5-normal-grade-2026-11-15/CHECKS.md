# Fresh verification: source grade and readback bounds

**Step 2 remains open.** [Construction and limits](CONSTRUCTION.md).

| Fresh stage | Exit | Wall seconds |
| --- | ---: | ---: |
| [fresh](acceptance/fresh.command.json) | 0 | 113.901297 |
| [kernel](acceptance/kernel.command.json) | 0 | 32.240622 |
| [pristine-build](acceptance/pristine-build.command.json) | 0 | 3.482802 |
| [pristine-kernel](acceptance/pristine-kernel.command.json) | 0 | 6.384681 |

Fresh source-only acceptance covers 69 explicit declarations / 504 closed reports, 145 sources / 146 objects. All four completions were retrieved. Recursive VM assumptions exactly match freshly built pristine upstream: inherited dependent functional extensionality, predicative Set, no unsafe fixpoints, assumed positivity or type-in-type. All explicitly audited declarations are closed. This is focused closure acceptance, not complete repository CI.

The [feedback index](feedback-index.json) retains 30 checks, exit counts {'0': 14, '1': 15, '124': 1}, with source versions, dependency closure, commands, logs and exact tool receipts. Launch, process completion and retrieval are separate events; reasoning gaps are not compiler runtime.

All 2,613 prior proof files and Git HEAD/index/staged bytes are preserved; ten additions give 2,623. The original strong workers/checkers, source, PTS, A/C/J, CI and note/PDF are unchanged. No commit/push or active checker at finalization.

Preparation and both builds completed and were retrieved before their dependent stages. Snapshot and pristine hashes were checked at every stage. One warm dependency build timed out at 120 seconds before reaching the target module. The native comparison import was narrowed to the memory lemmas it uses; the timeout was not raised. A separate dependency-preflight failure and its raw receipt are retained in preflight/producer01. It preceded compilation and is not counted as a compiler failure.

Auxiliary grades are bounded in original length, source normalization profiles have linear tower height, and complete source-comparison list/certificate bounds fit the supplied tower. Whole auxiliary field/construction bounds, full trace checking costs and actual EA deductions remain open. This checkpoint is not the step-2 endpoint.
