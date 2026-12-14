# Computed substitution and finite schedules — accepted 5 November 2026

Four new modules implement a total pure certificate-stream worker, its ordered
context splice, exact computed root-beta coverage and finite weak-head execution.
They retain original annotated substitution, distinct occurrence slots and the
untouched suffix. The root theorem derives every replacement check from the
actual accepted input. Supplied source-only schedules feed each computed proof
into the next step; no target oracle, normalization or native program is claimed.

## Fresh verification

The [sealed runner](runner/README.md) was prepared and independently reviewed
before root confirmed the final four-source freeze. All stages use the pinned
Rocq 9.2 / OCaml 4.14.2 / Dune 3.23.1 / Equations 1.3.2+9.2 toolchain.
Exact versions, arguments, launch/completion/retrieval times and exits are in
[acceptance](acceptance/final.json). Commands from the repository root were:

```sh
python3 _build/resource-transform-20261105/audit-runner/seal.py --root-final-list-confirmed
python3 _build/resource-transform-20261105/audit-runner/prepare.py
python3 _build/resource-transform-20261105/audit-runner/authorize.py --freeze-confirmed
python3 _build/resource-transform-20261105/audit-runner/run.py fresh
python3 _build/resource-transform-20261105/audit-runner/run.py pristine-build
python3 _build/resource-transform-20261105/audit-runner/retrieve.py pristine-build
python3 _build/resource-transform-20261105/audit-runner/run.py pristine-kernel
python3 _build/resource-transform-20261105/audit-runner/retrieve.py fresh
python3 _build/resource-transform-20261105/audit-runner/run.py kernel
python3 _build/resource-transform-20261105/audit-runner/retrieve.py pristine-kernel
python3 _build/resource-transform-20261105/audit-runner/retrieve.py kernel
python3 _build/resource-transform-20261105/audit-runner/final.py
python3 _build/resource-transform-20261105/audit-runner/archive.py
```

Fresh and pristine builds ran independently in separate source-only workspaces.
Their attached sessions were retrieved before dependent stages were launched.
Every checker had a 600-second timeout; none timed out or skipped a dependency.

| Stage | Seconds | Exit |
| --- | ---: | ---: |
| Fresh build | 57.163 | 0 |
| Full recursive VM kernel | 24.125 | 0 |
| Pristine build | 2.946 | 0 |
| Pristine recursive kernel | 6.618 | 0 |

All 106 explicit public declarations are closed; the build contains 202 closed
reports. All 42 compiled project sources match frozen and live bytes. The
complete recursive assumption inventory equals freshly rebuilt pristine723cf2e:
inherited dependent functional extensionality only, no unsafe entries. All 1779
prior proofs and Git HEAD/index/staged/proofdiff are unchanged. Registration
checks enforce the exact insertion-only Dune delta at every stage, including
the cumulative main audit alias. The archive verifies 44 artifacts and 64 source
references against a 21-file runner seal. No checker remains active.

## Feedback and presentation

Retained feedback: [Splice](worker-splice/stages.json),
[Transform](worker-transform/RESULT.md), [root wrapper](worker-beta/RESULT.md),
[finite schedules](worker-head/final.json). All failed versions and results are
preserved. The initial live incremental call failed before Rocq because an old
verification archive contains a discoverable dune-project; source-only feedback
snapshots avoided that collision without changing archives or CI. The separate
[Dune alias check](dune-alias-check/result.json) verifies both cumulative inputs.
The Head feedback source-name filter omitted snapshots of its own module;
[recovery](worker-head/source-recovery.json) records final compiled/live capture
and exact earlier bytes recovered against the original input hashes. No log,
exit or timestamp was reconstructed. The fresh audit used the final frozen bytes.

The [note audit](note/audit.json) passes build29.244s and inspection39.067s:
33 pages rendered, 271 proof badges and 283 local links verified; representative
pages were visually checked. Only four substitution paragraphs changed. All 2247
Rocq/Agda/MM0 inputs remained stable during the note build. The 43 note artifacts
and all current 1783 Rocq/Agda proof sources pass the
[durable final postcheck](FINAL-CHECK.json), run by `python3 FINAL-CHECK.py` from
this directory. No unchanged Agda/MM0 rebuild or full-repository CI is claimed.

The [next gate](NEXT-NATIVE-TRANSPORT.md) is native occurrence traversal,
constructed output graphs/generation and forward low-validity transport.
Original-PTS adequacy and internal consistency remain open. No staging, commit
or push was performed.
