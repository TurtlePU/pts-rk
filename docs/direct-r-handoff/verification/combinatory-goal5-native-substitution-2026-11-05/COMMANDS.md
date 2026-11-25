# Native selected-occurrence streams — acceptance, 5 November 2026

Ten new modules pass [fresh acceptance](acceptance/final.json):217 public
declarations closed,338 total closed reports and59 compiled/frozen/live source
matches. The complete recursive VM inventory equals fresh pristine723cf2e:
only the inherited functional-extensionality assumption, with no unsafe entry.
All1783 earlier proofs, HEAD, index, staged state and tracked-proof diff are
unchanged. The final1793 proof files are accounted for. Live Dune registration
is insertion-only, including a verified cumulative audit alias.

| Stage | Seconds | Exit | Evidence |
| --- | ---: | ---: | --- |
| Pristine build | 2.706413 | 0 | [Command](acceptance/pristine-build.command.json), [result](acceptance/pristine-build.result.json) |
| Pristine recursive VM | 6.048777 | 0 | [Command](acceptance/pristine-kernel.command.json), [result](acceptance/pristine-kernel.result.json) |
| Fresh candidate build | 286.852828 | 0 | [Command](acceptance/fresh.command.json), [result](acceptance/fresh.result.json) |
| Initial kernel invocation | 0.074935 | 1 | [Command](acceptance/kernel.command.json), [failure](acceptance/kernel.log) |
| Corrected full recursive VM | 221.542589 | 0 | [Command](acceptance/kernel-corrected.command.json), [result](acceptance/kernel-corrected.result.json) |

Every process result was retrieved separately; the corresponding retrieved.json
records retain those observations. No checker is active. The first kernel
command stopped before proof replay: a parent -Q binding shadowed the earlier
Interpretation_of_R child binding. The original runner and failed evidence stay
unchanged. A separately sealed [recovery](kernel-recovery/README.md) reorders
exactly the same bindings parent-first, preserving all options, the600s bound,
full recursion and VM checking. The compiled object hashes also remain exact.
The [final-checker delta](kernel-recovery/final-delta.diff) retains every original
coverage, source, registration, Git and pristine-assumption gate. Final metadata
names the actual successful stage kernel-corrected and retains the first failure.

The toolchain is Rocq9.2, OCaml4.14.2, Dune3.23.1 and Equations1.3.2+9.2;
see [versions](acceptance/versions.log). The source-only snapshot used a new
absolute build directory, with no seeded interfaces. It preserves the original
PTSrk, Interpretation_of_R and PTSrk.SelfConsistency library names. This focused
closure audit is not full-repository CI or an unchanged Agda/MM0 rebuild.

The following one-shot commands were run from the repository root. Their sealed
stages intentionally refuse to overwrite previous results; use a new reviewed
workspace for future candidates.

```bash
python3 _build/resource-native-20261105/audit-runner/seal.py --root-final-list-confirmed
python3 _build/resource-native-20261105/audit-runner/prepare.py
python3 _build/resource-native-20261105/audit-runner/authorize.py --freeze-confirmed
python3 _build/resource-native-20261105/audit-runner/run.py pristine-build
python3 _build/resource-native-20261105/audit-runner/retrieve.py pristine-build
python3 _build/resource-native-20261105/audit-runner/run.py pristine-kernel
python3 _build/resource-native-20261105/audit-runner/retrieve.py pristine-kernel
python3 _build/resource-native-20261105/audit-runner/run.py fresh
python3 _build/resource-native-20261105/audit-runner/retrieve.py fresh
python3 _build/resource-native-20261105/audit-runner/run.py kernel
python3 _build/resource-native-20261105/audit-runner/retrieve.py kernel
python3 _build/resource-native-20261105/kernel-recovery/seal-recovery.py --root-recovery-confirmed
python3 _build/resource-native-20261105/kernel-recovery/run-kernel.py --root-recovery-authorized
python3 _build/resource-native-20261105/kernel-recovery/retrieve-kernel.py
python3 _build/resource-native-20261105/kernel-recovery/final-recovery.py
python3 _build/resource-native-20261105/audit-runner/archive.py
```

The acceptance archive verifies166 artifacts and79 canonical source references;
the original runner has24 sealed files and its additive recovery8. Feedback
evidence is separate: [selected/projection](worker-native/RESULT.md),
[list operations](worker-consumer/RESULT.md) and
[standard realization](worker-realization/RESULT.md). It retains source versions,
elaboration failures and two180s implicit-application timeouts. Explicitly
instantiating constructor beta lemmas resolved those timeouts without changing
programs, theorem statements or limits. The inventory scanner's pre-seal
`with Some` false positive and its positive/negative regression fixtures are
also retained in [review evidence](runner-review/coverage-correction.json).
Historical unrecorded workspace configurations are not claimed as verified
stage inputs; worker reports distinguish canonical source hashes, recovered
hash-matched configurations and current-only observations.

The [note audit](note/audit.json) passes build26.055s/inspection37.207s:33 rendered
pages,271 badges and283 verified local links. Only the153-word native-component
paragraph changed. The pending projection proof's concurrent tactic-only edit
is recorded separately from2256 unchanged proof inputs; its final accepted hash
is bound by the [addendum](note/final-candidate-addendum.json). No unchanged PDF
was rebuilt for that proof edit. Forty-five note artifacts and the addendum
are hash-checked by [FINAL-CHECK.py](FINAL-CHECK.py).

The result is native selected-variable/list execution, generation and exact
data computation. General traversal, Analysis/forward Valid, original-PTS
adequacy and internal consistency remain open. The [next gate](NEXT.md) is
independent iteration of zero-cutoff lifting, not another fixed identity case.
No staging, commit or push was performed.
