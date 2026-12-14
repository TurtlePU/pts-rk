# Fresh verification: raw-substitution field coverage

**Step 2 remains open.** [Construction and limits](CONSTRUCTION.md).

| Fresh stage | Exit | Wall seconds |
| --- | ---: | ---: |
| [fresh](acceptance/fresh.command.json) | 0 | 115.563381 |
| [kernel](acceptance/kernel.command.json) | 0 | 31.641139 |
| [pristine-build](acceptance/pristine-build.command.json) | 0 | 3.410468 |
| [pristine-kernel](acceptance/pristine-kernel.command.json) | 0 | 6.582890 |

Fresh source-only acceptance covers 50 explicit declarations / 507 closed reports, 131 sources / 132 objects. All four completions were retrieved. Recursive VM assumptions exactly match freshly built pristine upstream: inherited dependent functional extensionality, predicative Set, no unsafe fixpoints, assumed positivity or type-in-type. All explicitly audited declarations are closed. This is focused closure acceptance, not complete repository CI.

The [feedback index](feedback-index.json) retains 14 checks, exit counts {'1': 7, '0': 7}, with source versions, dependency closure, commands and logs. Every warm check has a saved exact tool receipt. Launch, process completion and retrieval are separate events; reasoning gaps are not compiler runtime.

All 2,760 prior proof files and Git HEAD/index/staged bytes are preserved; 4 additions give 2,764. The original strong workers/checkers, source, PTS, A/C/J, CI and note/PDF are unchanged. No commit/push or active checker at finalization.

Preparation and both builds completed and were retrieved before dependent stages. All source/pristine hashes were checked throughout. Warm proof failures are retained. There were no timeouts or interruptions. Fresh acceptance succeeded on its first attempt; every acceptance stage has an exact tool receipt.

Raw-subject substitution now bounds every actual output witness from original input memory, including arbitrary reducible lambda images. Original-source field/code/work bounds and actual EA deductions remain open.
