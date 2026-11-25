# Replacement triple acceptance runner

This is a new November4–5 audit, reconstructed from the durable accepted lifting runner. It does not recreate missing October metadata or reuse old object files. The worker creates the source-only snapshot and inventory. Root alone records the explicit source freeze and launches verification.

Working root: `/Users/akuklev/air/pts-rk/_build/verification/resource-triple-20261104`.
Durable runner: `docs/direct-r-handoff/verification/combinatory-goal5-triple-2026-10-30/recovery-2026-11-04/runner`.
Final acceptance archive: the sibling `acceptance` directory, created only after every gate passes.

Commands, from repository root:

```
bash _build/verification/resource-triple-20261104/AUDIT.sh prepare
bash _build/verification/resource-triple-20261104/AUDIT.sh authorize --freeze-confirmed
bash _build/verification/resource-triple-20261104/AUDIT.sh build
bash _build/verification/resource-triple-20261104/AUDIT.sh pristine
python3 _build/verification/resource-triple-20261104/retrieve.py fresh pristine-build pristine-kernel
bash _build/verification/resource-triple-20261104/AUDIT.sh kernel
python3 _build/verification/resource-triple-20261104/retrieve.py kernel
bash _build/verification/resource-triple-20261104/AUDIT.sh final
python3 _build/verification/resource-triple-20261104/archive.py
```

Build and pristine may run in parallel after authorization. Keep every launched process attached and poll at most60seconds apart; retrieve the actual completed tool result before calling retrieve.py. The retrieval script records the current observation time, not a fabricated process timestamp. Do not rerun a stage in-place: stage starts and the snapshot/build roots refuse replacement. Failed logs remain evidence. Root must select a new run path for any restart.

Preserved gates: immutable source-only snapshot; all21 final source hashes from four durable freezes and matching final addendum; all1752 baseline proofs; all424 explicit declaration reports (including constructors), each closed; fresh aggregate build; full recursive rocq check with the supported VM flag and no admissions; fresh pristine build and recursive kernel at723cf2e; exact complete assumption-inventory equality; compiled/frozen/live source agreement; original HEAD/index/staged diff; retrieval of every stage; durable verified archive. Generated induction principles are checked by the recursive kernel.

Build/kernel bounds are7200seconds each, pristine stages600seconds each, following the accepted lifting audit. Exact argv, timestamps, exits, toolchain versions and logs are retained. Elapsed timestamps do not identify compiler CPU time or explain suspension/scheduling gaps.

Finalization reports newly appeared live `.v`/`.agda` files separately as unaudited. They are never added to the snapshot or acceptance claim. Every previously frozen proof must remain byte-identical. Documentation may evolve; Dune/nonproof snapshot deltas are recorded separately. No unchanged Agda/MM0 rebuild or full-repository CI is claimed.
