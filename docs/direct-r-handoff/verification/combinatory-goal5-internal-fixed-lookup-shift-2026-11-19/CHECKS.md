# Fresh verification: fixed-table shifted lookup

**Step 2 remains open; continue until complete.**

| Stage | Exit | Wall seconds | Process completion | Retrieved |
| --- | ---: | ---: | --- | --- |
| [fresh](acceptance/fresh.command.json) | 0 | 85.456210 | 2026-11-19T06:23:42.760973+00:00 | 2026-11-19 06:24:29 UTC |
| [kernel](acceptance/kernel.command.json) | 0 | 14.100955 | 2026-11-19T06:28:41.101795+00:00 | 2026-11-19 06:28:57 UTC |
| [pristine-build](acceptance/pristine-build.command.json) | 0 | 3.532528 | 2026-11-19T06:22:20.836976+00:00 | 2026-11-19 06:24:16 UTC |
| [pristine-kernel](acceptance/pristine-kernel.command.json) | 0 | 6.826027 | 2026-11-19T06:24:23.869649+00:00 | 2026-11-19 06:24:29 UTC |

15 explicit declarations / 413 closed reports, 191 sources / 192 objects. All four exact completions retrieved. Full recursive VM assumptions match freshly built pristine upstream: inherited dependent functional extensionality, predicative Set, no unsafe fixpoints, assumed positivity or type-in-type. All explicitly audited declarations are closed. Focused dependency-closure acceptance, not full repository CI.

A temporary elementary worker supplies the existing shifted-lookup certificate. Pure lookup reconstruction returns the actual EnvGet to the prescribed worker using bounds on the shifted list and index. The original Shift certificate is retained and the temporary model eliminated. Same-table old/fresh binder lookups and four universal deductions are proved. No new lookup induction or worker-replacement reconstruction is claimed.

open: FixedLookupShift constructs an elementary temporary worker, reuses actual shifted lookup, proves the result value bounded by the shifted list, reconstructs the literal EnvGet in the prescribed worker, and eliminates the temporary model. Same-table old and fresh binder entries and closed universal deductions are proved. Only shifted-list/index bounds control the destination capacity. Replacement/type transport, uniform joint totality, original binary-source coverage, bounded soundness and the literal cut remain.

The [feedback index](feedback-index.json) retains commands, closures, source versions and failures. The candidate uses exact combined feedback99. All selected feedback and fresh acceptance stages have exact receipts. A first successful kernel run lost its process-session/tool receipt during context compaction; its full log and runner result are retained in setup-failures/kernel-completion-receipt-gap. The identical check was repeated and its exact completion retrieved. No receipt was reconstructed. Failures concern imports and a local tactic-name collision; no mathematical premise was strengthened. Process completion and retrieval are recorded separately.

All 4,628 prior proof files and Git HEAD/index/staged bytes were preserved; 1 additions give 4,629. No note/PDF change, staging, commit or push. Continue bounded joint typing, original binary-source resource coverage, bounded soundness and the literal cut.
