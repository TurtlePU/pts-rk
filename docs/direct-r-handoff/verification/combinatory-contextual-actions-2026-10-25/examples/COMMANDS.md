# Contextual computation and coherence regression checks

Every attempt uses the frozen CHECK.sh, separate source/config/data directories,
the pinned Agda/Cubical toolchain and --safe. The incremental driver copies the
preceding fresh106 interfaces, but recompiles changed dependencies. Sources,
exact commands, driver, UTC times, exits and logs are preserved per attempt.
Stopped compiler PIDs were first identified read-only, then sent SIGTERM;
the driver recorded143. None is a claimed type error or accepted proof.

| Attempt | UTC start–finish | Exit | Candidate / observation |
| --- | --- | --- | --- |
| 01 | 15:28:08–15:32:47 | 143 | Concrete native unit/path proofs; trace later localized old left-unit comparison. |
| 02 | 15:32:47–15:34:39 | 143 | Native record projections in the unit RHS alone. |
| 03 | 15:34:32–15:37:24 | 143 | Category tests generic, then specialized; trace progressed to first projection. |
| 04 | 15:37:24–15:40:15 | 143 | All path tests generic; first-projection comparison remained expensive. |
| 05 | 15:40:08–15:42:14 | 143 | Explicit source contexts on congruence; same comparison. |
| 06 | 15:42:07–15:44:51 | 143 | Shared opaque first-projection adapter; progressed to type-unit comparison. |
| 07 | 15:44:52–15:54:25 | 143 | Shared type-unit adapter, final443 core; new beta proof-path comparison remained slow. |
| 08 | 15:54:50–15:56:20 | 0 | Final443 core/157 examples, two new beta computations stated pointwise; PASS90s, zero warnings. |

The independent live traces are archived in ../examples-trace. Early90s traces
include dependency checking; their last range alone is not a per-clause timing
or evidence of nontermination. Trace08 used the accepted443 interface and180s
but did not complete. Trace09's pointwise formulation passed in47s, checked:true
and no errors/warnings/goals. Ordinary08 above also rechecked the final core.

The accepted source differs from trace09 only by placing the Interval import
after the first80lines, which remain exactly the preceding eleven concrete-code
tests. All five earlier law-coherence assertions remain. First projection and
type identity now compute to checked opaque adapters, rather than externally
unfolding their underlying native proof objects. This distinction is explicit.

Six additional assertions test category associativity, arbitrary-q source
computed-type computation, pointwise native beta computation, pointwise derived
beta computation, and source beta/type preservation in the dependent example.
Twenty assertions are refl; the two dependent beta/type assertions use the
proved paths. The semantic instance is concretely realized, not assumed.

Final hashes:

- Core443:2ccbec207c094b2db15f8d6e78a8a3c62ae992b4bd98a3dbae7133037bb70d68.
- Examples157:46841069d5032b7e5a2c5a71d4bfaab222e48f50fefe03b187028837dc5c028a.

Reproduction invocation: `bash examples/CHECK.sh 08 incremental` from the
parent ledger directory with its original temporary workspace available.
Use a new attempt name for reruns; the driver refuses overwriting an attempt.
The root fresh aggregate is the final whole-closure acceptance gate.
