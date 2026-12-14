# Fresh verification: lean auxiliary memory

**Step 2 remains open.** [Construction and limits](CONSTRUCTION.md).

| Fresh stage | Exit | Wall seconds |
| --- | ---: | ---: |
| [fresh](acceptance/fresh.command.json) | 0 | 82.496177 |
| [kernel](acceptance/kernel.command.json) | 0 | 29.784131 |
| [pristine-build](acceptance/pristine-build.command.json) | 0 | 3.195473 |
| [pristine-kernel](acceptance/pristine-kernel.command.json) | 0 | 6.429218 |

Fresh source-only acceptance covers 37 explicit declarations / 363 closed reports, 108 sources / 109 objects. All four completions were retrieved. Recursive VM assumptions exactly match freshly built pristine upstream: inherited dependent functional extensionality, predicative Set, no unsafe fixpoints, assumed positivity or type-in-type. All explicitly audited declarations are closed. This is focused closure acceptance, not complete repository CI.

The [feedback index](feedback-index.json) retains 17 checks, exit counts {'1': 12, '0': 5}, with source versions, dependency closure, commands and logs. Every warm check has a saved exact tool receipt. Launch, process completion and retrieval are separate events; reasoning gaps are not compiler runtime.

All 2,751 prior proof files and Git HEAD/index/staged bytes are preserved; 4 additions give 2,755. The original strong workers/checkers, source, PTS, A/C/J, CI and note/PDF are unchanged. No commit/push or active checker at finalization.

Preparation and both builds completed and were retrieved before dependent stages. All source/pristine hashes were checked throughout. Warm proof failures are retained. There were no timeouts or interruptions. Fresh acceptance succeeded on its first attempt; every acceptance stage has an exact tool receipt.

Lean normal auxiliary memory and the ambient context bound complete fields. Literal renaming, normal-result sharing and rank-only substituted memory bounds are proved. Full hereditary output coverage, original-source field/code/work bounds and actual EA deductions remain open.
