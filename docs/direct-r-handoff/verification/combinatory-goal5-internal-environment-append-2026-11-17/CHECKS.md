# Fresh verification: bounded append and shift compatibility

**Step 2 remains open; continue until complete.**

| Stage | Exit | Wall seconds | Process completion | Retrieved |
| --- | ---: | ---: | --- | --- |
| [fresh](acceptance/fresh.command.json) | 0 | 109.004816 | 2026-11-17T13:02:43.861591+00:00 | 2026-11-17T13:02:59.420Z |
| [kernel](acceptance/kernel.command.json) | 0 | 15.027740 | 2026-11-17T13:03:26.214091+00:00 | 2026-11-17T13:04:28.174Z |
| [pristine-build](acceptance/pristine-build.command.json) | 0 | 3.797192 | 2026-11-17T13:00:58.652007+00:00 | 2026-11-17T13:01:56.812Z |
| [pristine-kernel](acceptance/pristine-kernel.command.json) | 0 | 6.382615 | 2026-11-17T13:02:04.203456+00:00 | 2026-11-17T13:02:59.514Z |

149 explicit declarations / 705 closed reports, 281 sources / 282 objects. All four exact completions retrieved. Full recursive VM assumptions match freshly built pristine upstream: inherited dependent functional extensionality, predicative Set, no unsafe fixpoints, assumed positivity or type-in-type. All explicitly audited declarations are closed. Focused dependency-closure acceptance, not full repository CI.

`ArithmeticEnvironmentAppendTotality.append_total` constructs an actual
append from two original EnvScope facts. It retains the source-dependent
output envelope and derives original EnvScope at the sum of their lengths.
`ArithmeticEnvironmentAppendShift.through_shifts` derives the original EnvShift
between appended environments from actual shifts of both parts.
`ArithmeticEnvironmentAppendBridge.construct_shifted` also constructs the
destination append witness and its scope; closed EA universal totality and
compatibility deductions are included. Finite models and numerical covers
remain explicit. No original typing or worker rule changed. Full binder
lifting, worker construction, measured raw work and consistency remain open.

Constructed typed environments, hereditary/raw typing preservation, worker/source coverage, measured raw-code history-plan selection, Bottom exclusion, bounded soundness and literal derives [] C^(2S) remain open. These operation and serialization theorems are not a consistency deduction.

The [feedback index](feedback-index.json) retains exact commands, source versions, dependencies, failures and tool receipts. No theorem or required check was weakened. Process completion and retrieval are recorded separately.

All 3,536 prior proof files and Git HEAD/index/staged bytes were preserved; 12 additions give 3,548. No note/PDF change, staging, commit or push. Continuation belongs in the separately pinned internal-iterated-environments draft workspace.
