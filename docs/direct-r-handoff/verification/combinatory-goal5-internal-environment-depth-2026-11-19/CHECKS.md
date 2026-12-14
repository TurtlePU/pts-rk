# Fresh verification: environment depth and cumulative code bounds

**Step 2 remains open; continue until complete.**

| Stage | Exit | Wall seconds | Process completion | Retrieved |
| --- | ---: | ---: | --- | --- |
| [fresh](acceptance/fresh.command.json) | 0 | 145.419893 | 2026-11-19T10:26:02.535285+00:00 | 2026-11-19 10:26:11 UTC |
| [kernel](acceptance/kernel.command.json) | 0 | 16.708782 | 2026-11-19T10:27:23.417403+00:00 | 2026-11-19 10:27:55 UTC |
| [pristine-build](acceptance/pristine-build.command.json) | 0 | 3.200623 | 2026-11-19T10:23:40.956442+00:00 | 2026-11-19 10:24:28 UTC |
| [pristine-kernel](acceptance/pristine-kernel.command.json) | 0 | 6.840838 | 2026-11-19T10:25:49.550967+00:00 | 2026-11-19 10:26:11 UTC |

109 explicit declarations / 817 closed reports, 363 sources / 364 objects. All four exact completions retrieved. Full recursive VM assumptions match freshly built pristine upstream: inherited dependent functional extensionality, predicative Set, no unsafe fixpoints, assumed positivity or type-in-type. All explicitly audited declarations are closed. Focused dependency-closure acceptance, not full repository CI.

ArithmeticEnvironmentLength proves 2^(2^k)<=E for every literal EnvScope(n,k,E), and reflects the inequality to 2^k<=e when E<=2^e. EnvironmentShiftPolynomial proves F<=E*E for every literal EnvShift. IteratedEnvironmentCode bounds the EXISTING offset-plus-prefix representation by (e+1)*2^(16*(2*d+1)) in the exponent, using its actual adjacency theorem. If 2^d<=L, the logarithmic bound is the fixed polynomial (e+1)*(2*L*L)^16. The fully quantified EA deductions are closed. The represented environment is a premise of these bound theorems; its pre-existing construction remains separate. The final worker depth link is not yet proved.

open: actual environment length derives a logarithmic depth allowance; every original EnvShift obeys the square bound. Existing iterated representations have a proved cumulative budget which collapses to a fixed polynomial in the logarithmic allowance. Complete worker transport must still derive its source-depth link, then uniform joint totality/resources, original binary-source coverage, bounded soundness and the literal cut remain.

The [feedback index](feedback-index.json) retains commands, closures, source versions and import/name failures. The candidate uses exact combined feedback10. All feedback and acceptance stages have exact receipts, with no gaps or reconstructed receipts. Process completion and retrieval are recorded separately.

All 4,715 prior proof files and Git HEAD/index/staged bytes were preserved; 10 additions give 4,725. No note/PDF change, staging, commit or push. Continue bounded joint typing, original binary-source resource coverage, bounded soundness and the literal cut.
