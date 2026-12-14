# Fresh verification: dependent substitution naturality

**Step 2 remains open; continue until complete.**

| Stage | Exit | Wall seconds | Process completion | Retrieved |
| --- | ---: | ---: | --- | --- |
| [fresh](acceptance/fresh.command.json) | 0 | 515.193420 | 2026-11-19T00:15:30.156524+00:00 | 2026-11-19 00:15:55 UTC |
| [kernel](acceptance/kernel.command.json) | 0 | 56.009068 | 2026-11-19T00:16:52.058572+00:00 | 2026-11-19 00:18:45 UTC |
| [pristine-build](acceptance/pristine-build.command.json) | 0 | 3.384101 | 2026-11-19T00:06:58.346060+00:00 | 2026-11-19 00:07:41 UTC |
| [pristine-kernel](acceptance/pristine-kernel.command.json) | 0 | 6.994118 | 2026-11-19T00:07:48.988480+00:00 | 2026-11-19 00:10:29 UTC |

195 explicit declarations / 1884 closed reports, 1346 sources / 1347 objects. All four exact completions retrieved. Full recursive VM assumptions match freshly built pristine upstream: inherited dependent functional extensionality, predicative Set, no unsafe fixpoints, assumed positivity or type-in-type. All explicitly audited declarations are closed. Focused dependency-closure acceptance, not full repository CI.

NormalTypeNaturality.construct/closed derives the reordered original substitution and its actual readback from normality, actual source substitution/readback and three hereditary replacements. Quotes, the lifted normal environment, both diagonal environment readbacks and every temporary model/certificate are constructed and eliminated. Both tower segments and forward reserves remain explicit; no reordered hereditary-success premise is added.

open: dependent substitution naturality constructs the quotes, both diagonal environment readbacks, three raw replacement/readback results, interchange and the reordered original Substitute/ReadN. All temporary models and certificates are eliminated. Supplied forward reserves remain explicit. The per-step tower allocation does not yet give the required source-height estimate; sharp uniform transport bounds and bounded joint typing/source soundness/cut remain.

The [feedback index](feedback-index.json) retains commands, closures, source versions, failures, the bounded compiler timeout and exact completions. All selected candidate checks and all four fresh acceptance stages have exact tool receipts. Process completion and retrieval are recorded separately. All 6 candidate modules use exact feedback17. Feedback09 has only a process result because its tool receipt was lost at compaction; its source is rechecked by later exact checks. Feedback11 timed out at the bounded 120-second limit during model elimination; explicit bound renaming fixed it in12. Promotion first stopped at its whitespace guard before any mutation; feedback17 rechecks the corrected generator output.

All 4,495 prior proof files and Git HEAD/index/staged bytes were preserved; 6 additions give 4,501. No note/PDF change, staging, commit or push. Continue the sharp uniform transport bound before expanding generic typing infrastructure; then bounded joint typing, original-source bounded soundness and the literal cut.
