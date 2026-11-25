# Fresh verification: retained typing memory and pruning

**Step 2 remains open.** [Construction and limits](CONSTRUCTION.md).

| Fresh stage | Exit | Wall seconds |
| --- | ---: | ---: |
| [fresh](acceptance/fresh.command.json) | 0 | 80.760359 |
| [kernel](acceptance/kernel.command.json) | 0 | 30.433348 |
| [pristine-build](acceptance/pristine-build.command.json) | 0 | 3.518401 |
| [pristine-kernel](acceptance/pristine-kernel.command.json) | 0 | 6.602063 |

Fresh source-only acceptance covers 34 explicit declarations / 308 closed reports, 94 sources / 95 objects. All four completions were retrieved. Recursive VM assumptions exactly match freshly built pristine upstream: inherited dependent functional extensionality, predicative Set, no unsafe fixpoints, assumed positivity or type-in-type. All explicitly audited declarations are closed. This is focused closure acceptance, not complete repository CI.

The [feedback index](feedback-index.json) retains 11 checks, exit counts {'1': 7, '0': 4}, with source versions, dependency closure, commands, logs and exact tool receipts. Launch, process completion and retrieval are separate events; reasoning gaps are not compiler runtime.

All 2,631 prior proof files and Git HEAD/index/staged bytes are preserved; three additions give 2,634. The original strong workers/checkers, source, PTS, A/C/J, CI and note/PDF are unchanged. No commit/push or active checker at finalization.

Preparation and both builds completed and were retrieved before their dependent stages. Snapshot and pristine hashes were checked at every stage. Warm feedback has four passes and seven ordinary proof failures. No timeout or dependency-preflight failure occurred in this group.

Actual auxiliary typing/context fields now have safe retained memory and substituted-descendant bounds; every weak script can be pruned with a derived bound. Tracking the output auxiliary fields in these memory computations and initialization in original binary length remain open, as do actual EA deductions. This checkpoint is not the step-2 endpoint.
