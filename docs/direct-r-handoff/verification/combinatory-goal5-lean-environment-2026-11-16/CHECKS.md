# Fresh verification: hereditary and readback memory coverage

**Step 2 remains open.** [Construction and limits](CONSTRUCTION.md).

| Fresh stage | Exit | Wall seconds |
| --- | ---: | ---: |
| [fresh](acceptance/fresh.command.json) | 0 | 97.299157 |
| [kernel](acceptance/kernel.command.json) | 0 | 30.628060 |
| [pristine-build](acceptance/pristine-build.command.json) | 0 | 3.383957 |
| [pristine-kernel](acceptance/pristine-kernel.command.json) | 0 | 6.664233 |

Fresh source-only acceptance covers 64 explicit declarations / 496 closed reports, 126 sources / 127 objects. All four completions were retrieved. Recursive VM assumptions exactly match freshly built pristine upstream: inherited dependent functional extensionality, predicative Set, no unsafe fixpoints, assumed positivity or type-in-type. All explicitly audited declarations are closed. This is focused closure acceptance, not complete repository CI.

The [feedback index](feedback-index.json) retains 27 checks, exit counts {'1': 17, '0': 10}, with source versions, dependency closure, commands and logs. Every warm check has a saved exact tool receipt. Launch, process completion and retrieval are separate events; reasoning gaps are not compiler runtime.

All 2,755 prior proof files and Git HEAD/index/staged bytes are preserved; 5 additions give 2,760. The original strong workers/checkers, source, PTS, A/C/J, CI and note/PDF are unchanged. No commit/push or active checker at finalization.

Preparation and both builds completed and were retrieved before dependent stages. All source/pristine hashes were checked throughout. Warm proof failures are retained. There were no timeouts or interruptions. Fresh acceptance succeeded on its first attempt; every acceptance stage has an exact tool receipt.

Hereditary replacement and raw readback now cover every actual normal output witness and bound its complete fields from input memory. Raw-subject substitution, original-source field/code/work bounds and actual EA deductions remain open.
