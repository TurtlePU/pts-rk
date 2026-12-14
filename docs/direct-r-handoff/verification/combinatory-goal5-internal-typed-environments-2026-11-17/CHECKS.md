# Fresh verification: completed typed binder lift

**Step 2 remains open; continue until complete.**

| Stage | Exit | Wall seconds | Process completion | Receipt retrieved by |
| --- | ---: | ---: | --- | --- |
| [fresh](acceptance/fresh.command.json) | 0 | 301.740890 | 2026-11-17T18:02:26.342618+00:00 | 2026-11-17T18:05:16.378400+00:00 |
| [kernel](acceptance/kernel.command.json) | 0 | 27.767961 | 2026-11-17T18:03:11.461664+00:00 | 2026-11-17T18:05:16.378400+00:00 |
| [pristine-build](acceptance/pristine-build.command.json) | 0 | 3.480007 | 2026-11-17T17:57:28.081230+00:00 | 2026-11-17T18:05:16.378400+00:00 |
| [pristine-kernel](acceptance/pristine-kernel.command.json) | 0 | 6.456253 | 2026-11-17T17:58:37.604427+00:00 | 2026-11-17T18:05:16.378400+00:00 |

294 explicit declarations / 1690 closed reports, 738 sources / 739 objects. All four exact completions retrieved. Full recursive VM assumptions match freshly built pristine upstream: inherited dependent functional extensionality, predicative Set, no unsafe fixpoints, assumed positivity or type-in-type. All explicitly audited declarations are closed. Focused dependency-closure acceptance, not full repository CI.

The full typed binder lift constructs both context extensions, all fresh/successor typed entries, normality, scope and original source lookup coverage. Its first lift retains the old depth bound. Independent typing-shift and typed-model constructors are proved, with typing-shift carrier/table storage heights 197/202. Joint model instantiation remains explicit; no target success or model completeness is assumed.

Acyclic simultaneous model instantiation, typed single environments, joint rank/typing totality, supplied tower budget, original-source coverage, measured raw-code history-plan selection/work, Bottom exclusion, bounded soundness and literal derives [] C^(2S) remain open. These construction and transport theorems are not a consistency deduction.

The [feedback index](feedback-index.json) retains exact commands, source versions, dependencies, failures and tool receipts. No theorem or required check was weakened. Process completion and retrieval are recorded separately. The four exact receipts were retained on retrieval; their retrieval timestamps were not captured, so the table records a later explicit upper bound for retrieval.

All 3,630 prior proof files and Git HEAD/index/staged bytes were preserved; 34 additions give 3,664. No note/PDF change, staging, commit or push. Continuation belongs in the separately pinned internal-typed-models draft workspace; simultaneous model instantiation and typed single environments are next.
