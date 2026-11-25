# Fresh verification: bounded standard witnesses and executions

**Step 2 remains open.** [Construction and limits](CONSTRUCTION.md).

| Fresh stage | Exit | Wall seconds |
| --- | ---: | ---: |
| [fresh](acceptance/fresh.command.json) | 0 | 61.006335 |
| [kernel](acceptance/kernel.command.json) | 0 | 12.613335 |
| [pristine-build](acceptance/pristine-build.command.json) | 0 | 3.530002 |
| [pristine-kernel](acceptance/pristine-kernel.command.json) | 0 | 6.333561 |

Fresh source-only acceptance covers 105 explicit declarations / 262 closed reports, 67 sources / 68 objects. All four completions were retrieved. Recursive VM assumptions exactly match freshly built pristine upstream: inherited dependent functional extensionality, predicative Set, no unsafe fixpoints, assumed positivity or type-in-type. All explicitly audited declarations are closed. This is focused closure acceptance, not complete repository CI.

The [feedback index](feedback-index.json) retains 26 checks, exit counts {'1': 14, '0': 11, '124': 1}, with source versions, dependency closure, commands, logs and exact tool receipts. Launch, process completion and retrieval are separate events; reasoning gaps are not compiler runtime.

All 2,603 prior proof files and Git HEAD/index/staged bytes are preserved; ten additions give 2,613. The original strong workers/checkers, source, PTS, A/C/J, CI and note/PDF are unchanged. No commit/push or active checker at finalization.

Preparation and both builds completed and were retrieved before their dependent stages. Snapshot and pristine hashes were checked at every stage. One warm check timed out at 120 seconds; profiling identified expensive nonlinear polynomial expansion, replaced by established monotonicity lemmas. The timeout was not raised.

Source standard-program codes and complete readback pullback lists now have fixed tower-height overhead. Whole auxiliary construction bounds and actual EA deductions remain open. This checkpoint is not the step-2 endpoint.
