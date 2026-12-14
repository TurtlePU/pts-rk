# Joint quantitative resources — commands and evidence

Accepted on 2026-11-09: **36 additive modules, 573 explicit public declarations,
1,050 total closed reports, 160 source files and 161 compiled objects**.
[Final verification](acceptance/final.json) and [strict release](acceptance/release-final.json)
preserve all 2,384 prior proof files, the exact 36 additions, original core/ZFC,
pinned vendor files, configurations and Git HEAD/index/staged bytes. All 2,420
current proof files are accounted for; the observed outside-proof delta is zero.

The [immutable acceptance archive](acceptance/manifest.json) contains 218 artifacts
and [181 canonical source references](acceptance/source-map.json). Final SHA256:
`ec7a0e8c2a15b45cde3c24815350caa021ca1e8a83e454a22676ae321341fba9`;
manifest SHA256:
`c9a17f2e9c3f3de084b8752b17af754f976693649f2660c19eda45e95c8d6a7e`.

## Environment and bounded feedback

[Setup](SETUP.md) records Rocq core/runtime 9.2.0, OCaml 4.14.2, Dune 3.23.1,
Equations 1.3.2+9.2 and Stdlib 9.1.0. Feedback used the unchanged
`tools/check-rocq-dev.sh` with exact authenticated dependency objects:

```sh
python3 _build/positive-joint-resources-20261108/feedback/check.py \
  WORKER LABEL MODULE --seconds 60 --cache EXACT_PEER/build/default
```

Each label denotes a retained attempt. Measured expensive checks used separately
authorized larger limits. [All 209 attempts](worker-feedback/attempts.json) retain
their exact sources, commands, logs and results: 55 exits of 0 (including
proof-free preparations), 17 timeouts and 137 other nonzero exits. The
[feedback manifest](worker-feedback/manifest.json) retains 6,690 artifacts with
source/script versions deduplicated.

The [receipt inventory](worker-feedback/tool-retrieval-inventory.json) records
208 actual completion receipts and one failed-result recovery: SuccessfulPeaks
attempt 10 lost its original launch/session metadata during compaction. Its
retained failure was recovered; no original completion receipt is invented.
Every final candidate has an actual retrieved successful check. Retired duplicate
MemoryNormalization evidence and all failed prerequisite preparations remain
retained. [The summary](worker-feedback/summary.json) derives these counts from
this gate's inventory; focused feedback is separate from fresh acceptance.

## Fresh acceptance

After independent declaration/import review and the exact two Dune insertions,
the source-only freeze was prepared and confirmed with:

```sh
python3 _build/positive-joint-resources-20261108/audit-runner/seal.py --root-final-list-confirmed
python3 _build/positive-joint-resources-20261108/audit-runner/prepare.py
python3 _build/positive-joint-resources-20261108/audit-runner/authorize.py --freeze-confirmed
```

The fresh snapshot contains 167 files, including all 160 actual source inputs;
the independent pristine snapshot contains 14 original inputs. Neither contained
compiled objects at preparation. [Independent snapshot review](review/coherence-source-snapshot-review.json)
binds those inputs to the live sources and sealed runner. Builds use original
library names and a fresh absolute build directory.

The actual stage commands were:

```sh
python3 _build/positive-joint-resources-20261108/audit-runner/run.py fresh
python3 _build/positive-joint-resources-20261108/audit-runner/run.py pristine-build
python3 _build/positive-joint-resources-20261108/audit-runner/retrieve.py pristine-build
python3 _build/positive-joint-resources-20261108/audit-runner/run.py pristine-kernel
python3 _build/positive-joint-resources-20261108/audit-runner/retrieve.py pristine-kernel
python3 _build/positive-joint-resources-20261108/audit-runner/retrieve.py fresh
python3 _build/positive-joint-resources-20261108/audit-runner/run.py kernel
python3 _build/positive-joint-resources-20261108/audit-runner/retrieve.py kernel
```

Fresh and pristine builds ran independently. Each `retrieve.py` followed retrieval
and retention of the original tool completion; each kernel waited for its own
retrieved build. All four stages exited 0 with successful preservation checks.

| Stage | Runner elapsed seconds | Actual completion |
| --- | ---: | --- |
| Fresh compile and exhaustive reports | 3,389.685548 | [f27566](acceptance/fresh.tool-completion.json) |
| Complete recursive VM kernel | 2,294.874569 | [43ba69](acceptance/kernel.tool-completion.json) |
| Fresh pristine build | 3.008493 | [c064f0](acceptance/pristine-build.tool-completion.json) |
| Fresh pristine recursive kernel | 6.418430 | [8a5e0a](acceptance/pristine-kernel.tool-completion.json) |

Approved limits were 10,800 s fresh, 14,400 s full VM and 600 s per pristine
stage, with two build jobs. All actual completion bodies match the persisted
results. [The full polling chronology](review/stage-tool-observations/manifest.json)
retains launch, poll and retrieval observations separately from process timestamps.
The fresh UTC interval was 17,865.882636 s, while the runner measured
3,389.685548 s. [Both measurements are retained](acceptance/fresh-timing-completion.json)
without a cause attribution; no process restart or budget change occurred.
The [scoped process query](acceptance/task-process-observation-01.json) was
unavailable and supplied no CPU observation.

Complete recursive VM checking preserves all compiled objects and has the exact
same assumption inventory as a fresh pristine `723cf2e` build: only inherited
`functional_extensionality_dep`, with no type-in-type, unsafe fixpoints or assumed
positivity. All 573 explicitly requested reports are closed; generated declarations
are covered by recursive kernel checking. This audits the actual dependency closure,
not the entire repository CI suite.

After every stage passed, the strict release commands were:

```sh
python3 _build/positive-joint-resources-20261108/release.py finalize
python3 _build/positive-joint-resources-20261108/release.py archive
```

Both completed with actual exit 0; [release receipts](review/release-tool-retrievals.json)
retain `ba48bc` and `2632ed`. Every archived artifact and canonical reference was
then reread and hash-verified. No proof source, sealed runner, Git staging or commit
changed during acceptance.

The mathematical scope is recorded in [CONSTRUCTION](CONSTRUCTION.md). These are
external quantitative bounds for the actual typed source run/history and finite
native auxiliary construction, with explicit method-head/count/input interfaces.
Exact arithmetic code/domain closure, bit-runtime bounds, native internal admission
and a consistency inhabitant remain outside this accepted gate.
