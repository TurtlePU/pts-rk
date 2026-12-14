# Fresh verification: polynomial environment lifting

**Step 2 remains open; continue until complete.**

| Stage | Exit | Wall seconds | Process completion | Retrieved |
| --- | ---: | ---: | --- | --- |
| [fresh](acceptance/fresh.command.json) | 0 | 107.950400 | 2026-11-19T09:59:30.301393+00:00 | 2026-11-19 10:00:05 UTC |
| [kernel](acceptance/kernel.command.json) | 0 | 14.988688 | 2026-11-19T10:02:51.726380+00:00 | 2026-11-19 10:02:51 UTC |
| [pristine-build](acceptance/pristine-build.command.json) | 0 | 3.681176 | 2026-11-19T09:57:46.030963+00:00 | 2026-11-19 10:00:05 UTC |
| [pristine-kernel](acceptance/pristine-kernel.command.json) | 0 | 6.448394 | 2026-11-19T10:02:43.450191+00:00 | 2026-11-19 10:02:52 UTC |

96 explicit declarations / 608 closed reports, 251 sources / 252 objects. All four exact completions retrieved. Full recursive VM assumptions match freshly built pristine upstream: inherited dependent functional extensionality, predicative Set, no unsafe fixpoints, assumed positivity or type-in-type. All explicitly audited declarations are closed. Focused dependency-closure acceptance, not full repository CI.

ArithmeticPolynomialEnvironmentTotality proves actual EnvShift and output EnvScope by bounded induction on the original environment code, with output F<=E*E. All entry shifts use the same polynomial original target. ArithmeticFixedPolynomialEnvironmentShift.construct recovers source EnvScope in constructed temporary models and returns both results in the exact original worker. Only original and worker model premises and polynomial input-query capacities are required. The helper models are eliminated. Closed quantified interfaces and logarithmic capacity bounds are checked; the latter use affine level 14/10 in the exponent, not new tower levels.

open: original environment lifting now constructs actual EnvShift and output EnvScope with squared output codes in the exact same worker. Capacities are polynomial in the literal input query; both helper models are eliminated. Complete worker transport, uniform joint totality/resources, original binary-source coverage, bounded soundness and the literal cut remain.

The [feedback index](feedback-index.json) retains commands, closures, source versions and import/name failures. The candidate uses exact combined feedback08. All feedback and acceptance stages have exact receipts, with no gaps or reconstructed receipts. Process completion and retrieval are recorded separately.

All 4,705 prior proof files and Git HEAD/index/staged bytes were preserved; 10 additions give 4,715. No note/PDF change, staging, commit or push. Continue bounded joint typing, original binary-source resource coverage, bounded soundness and the literal cut.
