# Fresh verification: same-model readback shapes and bounded cases

**Step 2 remains open; continue until complete.**

| Stage | Exit | Wall seconds | Process completion | Retrieved |
| --- | ---: | ---: | --- | --- |
| [fresh](acceptance/fresh.command.json) | 0 | 58.729897 | 2026-11-18T14:26:16.112011+00:00 | 2026-11-18T14:26:24.790Z |
| [kernel](acceptance/kernel.command.json) | 0 | 15.003510 | 2026-11-18T14:26:40.054595+00:00 | 2026-11-18T14:26:57.399Z |
| [pristine-build](acceptance/pristine-build.command.json) | 0 | 3.234809 | 2026-11-18T14:27:00.858918+00:00 | 2026-11-18T14:27:27.317Z |
| [pristine-kernel](acceptance/pristine-kernel.command.json) | 0 | 6.378721 | 2026-11-18T14:27:33.943834+00:00 | 2026-11-18T14:27:54.711Z |

69 explicit declarations / 455 closed reports, 212 sources / 213 objects. All four exact completions retrieved. Full recursive VM assumptions match freshly built pristine upstream: inherited dependent functional extensionality, predicative Set, no unsafe fixpoints, assumed positivity or type-in-type. All explicitly audited declarations are closed. Focused dependency-closure acceptance, not full repository CI.

One bounded induction extracts NShape, AShape and WShape from actual readback facts in the same model. Beta and both expansion cases derive their certificate bounds; expansion preserves the worker count. Raw bounds remain explicit.

The first fresh build has a documented tool-receipt gap. Its command, result and log are preserved; a second build in a new absolute directory supplies the accepted fresh evidence. No receipt was reconstructed.

open: same-model bounded EA induction derives NShape, AShape and WShape from actual ReadN, ReadA and WeakTarget facts. Literal beta and both expansion readbacks now derive their shape and certificate-capacity guards from actual recursive readbacks and proved mass budgets. Expansion preserves the worker count. The joint recursive readback theorem and uniform raw-term/environment capacities remain, followed by dependent type naturality and bounded joint typing; later native coverage, final resource discharge and the literal internal consistency target remain open.

The [feedback index](feedback-index.json) retains commands, closures, source versions, failures and exact completions. All selected candidate checks and all four fresh acceptance stages have exact tool receipts. Process completion and retrieval are recorded separately.

All 4,287 prior proof files and Git HEAD/index/staged bytes were preserved; 6 additions give 4,293. No note/PDF change, staging, commit or push. Continue with joint recursive readback and raw/environment capacities, then dependent type naturality and joint typing.
