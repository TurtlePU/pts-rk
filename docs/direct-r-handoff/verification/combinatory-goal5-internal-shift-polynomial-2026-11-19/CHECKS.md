# Fresh verification: polynomial bound for original Shift

**Step 2 remains open; continue until complete.**

| Stage | Exit | Wall seconds | Process completion | Retrieved |
| --- | ---: | ---: | --- | --- |
| [fresh](acceptance/fresh.command.json) | 0 | 63.681951 | 2026-11-19T09:25:08.892526+00:00 | 2026-11-19 09:25:10 UTC |
| [kernel](acceptance/kernel.command.json) | 0 | 14.917000 | 2026-11-19T09:25:47.923735+00:00 | 2026-11-19 09:26:30 UTC |
| [pristine-build](acceptance/pristine-build.command.json) | 0 | 4.180174 | 2026-11-19T09:24:09.391149+00:00 | 2026-11-19 09:24:31 UTC |
| [pristine-kernel](acceptance/pristine-kernel.command.json) | 0 | 6.677057 | 2026-11-19T09:24:50.205001+00:00 | 2026-11-19 09:25:31 UTC |

79 explicit declarations / 413 closed reports, 172 sources / 173 objects. All four exact completions retrieved. Full recursive VM assumptions match freshly built pristine upstream: inherited dependent functional extensionality, predicative Set, no unsafe fixpoints, assumed positivity or type-in-type. All explicitly audited declarations are closed. Focused dependency-closure acceptance, not full repository CI.

ArithmeticShiftPolynomial.bound proves u <= t*t for every actual original Shift(k,t,u), uniformly in the finite model and cutoff. The proof uses bounded code induction, original Positive/Natural clause inversion and the original polynomial pairing. The exceptional code-one successor is explicit and absorbed by the variable constructor. All original term constructors, including lambda annotations, are covered. The fully quantified theorem is a literal closed EA deduction. This bounds accepted shifts; polynomial construction/recovery and transport of complete hidden worker computations remain open.

open: every actual original single Shift has output code at most the square of its input, by a bounded EA induction and a literal closed universal deduction. The finite carrier and cutoff do not enter the bound. Polynomial construction/recovery and worker transport, uniform joint totality/resources, original binary-source coverage, bounded soundness and the literal cut remain.

The [feedback index](feedback-index.json) retains commands, closures, source versions and import/name failures. The candidate uses exact combined feedback99. All feedback and acceptance stages have exact receipts, with no gaps or reconstructed receipts. Process completion and retrieval are recorded separately.

All 4,684 prior proof files and Git HEAD/index/staged bytes were preserved; 10 additions give 4,694. No note/PDF change, staging, commit or push. Continue bounded joint typing, original binary-source resource coverage, bounded soundness and the literal cut.
