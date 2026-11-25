# Base peak and resource bounds: verification commands

The five-module gate is **accepted**: **55 explicit public declarations** have closed reports, with **165 closed reports** in the complete build, **56 exact source files** and **57 objects**. The full recursive VM inventory equals fresh pristine `723cf2e` byte-for-byte: inherited dependent functional extensionality only, no type-in-type, unsafe fixpoints or assumed positivity. See the [final result](acceptance/final.json), [public reports](acceptance/public-reports.json), [inventory](acceptance/inventory.txt) and [strict release](acceptance/release-final.json).

All **2,379 prior proof files**, original core/ZFC, vendor, configurations and HEAD/index/staged bytes are preserved. The five additions give **2,384 current proof files**. Dune contains exactly the approved module/alias insertions, SHA `67c8afb838268721c7cdb6ae6d84b33424170b1d03d5c6cb9d3fb88b4dca3688`. The TeX/PDF remains byte-identical; no document build occurred. [SETUP](SETUP.md) records the baseline and authenticated cache provenance. This is dependency-closure acceptance, not full repository CI.

Pinned versions are Rocq core/runtime **9.2.0**, OCaml **4.14.2**, Dune **3.23.1**, Equations **1.3.2+9.2**, and Stdlib **9.1.0**. Git reads use `GIT_OPTIONAL_LOCKS=0`. Fresh acceptance used a new absolute source-only build directory, without warm objects.

| Stage | Seconds | Actual session | Launch → completion | Exit |
|---|---:|---:|---|---:|
| Fresh build/public reports | 75.901300 | 23651 | `fa8819` → `86aad2` | 0 |
| Full recursive VM | 28.759171 | 42994 | `050c5c` → `e5e5cf` | 0 |
| Fresh pristine build | 3.231131 | 21664 | `e4783a` → `c5f346` | 0 |
| Fresh pristine VM | 6.457615 | 52486 | `4ec7d8` → `e0a817` | 0 |

All four actual completion objects were retrieved; their output bodies equal the retained stage results. The [receipt inventory](acceptance/tool-retrieval-confirmations.json) distinguishes launch, driver completion and retrieval timestamps. No stage receipt was lost or reconstructed. Each build result was retrieved before its kernel stage. All postchecks passed and compiled objects stayed unchanged through the full kernel check. Budgets were 1,200 seconds for fresh/full kernel and 600 seconds for pristine stages, with two build jobs.

The executed commands were:

```sh
python3 _build/positive-peak-resources-20261108/audit-runner/seal.py --root-final-list-confirmed
python3 _build/positive-peak-resources-20261108/audit-runner/prepare.py
python3 _build/positive-peak-resources-20261108/audit-runner/authorize.py --freeze-confirmed
python3 _build/positive-peak-resources-20261108/audit-runner/run.py fresh
python3 _build/positive-peak-resources-20261108/audit-runner/run.py pristine-build
python3 _build/positive-peak-resources-20261108/audit-runner/retrieve.py pristine-build
python3 _build/positive-peak-resources-20261108/audit-runner/run.py pristine-kernel
python3 _build/positive-peak-resources-20261108/audit-runner/retrieve.py pristine-kernel
python3 _build/positive-peak-resources-20261108/audit-runner/retrieve.py fresh
python3 _build/positive-peak-resources-20261108/audit-runner/run.py kernel
python3 _build/positive-peak-resources-20261108/audit-runner/retrieve.py kernel
python3 _build/positive-peak-resources-20261108/release.py finalize > _build/positive-peak-resources-20261108/audit/finalize.stdout.log 2> _build/positive-peak-resources-20261108/audit/finalize.stderr.log
python3 _build/positive-peak-resources-20261108/release.py archive
```

Fresh and pristine builds ran independently. Expanded commands, original library mappings and timeouts remain in `acceptance/*.command.json`. Full recursive checking used `rocq check -o -bytecode-compiler yes` with parent-before-child namespace mappings. Seal/preparation/authorization actually completed as `0c9dd2`, `dff639`, `3c2180`; strict finalization `3cdef2` and archive `89acad` exited 0. The [full finalization output](acceptance/finalize.stdout.log), [preparation receipt](review/preparation-tool-retrieval.json) and [archive receipt](review/archive-tool-retrieval.json) are retained.

The [focused archive](worker-feedback/summary.json) retains **18 compiler attempts**: five successes and 13 failures, with no preparation-only attempts, timeouts or missing actual receipts. Final attempts were PeakEnvelope 02, TraceBounds 03, FrameBounds 02, BaseResources 10 and BaseResourceBounds 01. Every failed source/log and actual launch/completion is retained in the [attempt inventory](worker-feedback/attempts.json) and [receipt inventory](worker-feedback/tool-retrieval-inventory.json). The 583-artifact feedback manifest deduplicates source/script versions; its receipt narrative derives from these records. [Source origins](runner/source-origins.json) pin every final successful version.

Focused commands used unique worker/attempt labels and authenticated peers:

```sh
python3 _build/positive-peak-resources-20261108/feedback/check.py WORKER LABEL MODULE --seconds 60
```

New peer caches were supplied explicitly with `--cache _build/positive-peak-resources-20261108/PEER/build/default`. Production and independent sentence inventories agree on all 55 declarations; an additional anchored cross-check agrees. Proof-free parser/protection fixtures and pinned Dune alias reachability passed. The [prelaunch observation](review/source-only-ready.json) records 63 snapshot files, 14 pristine files and zero compiled objects before the separate builds started.

Two infrastructure-only diagnostics are retained separately from the 18 proof attempts: the setup finalizer caught an old task path in its exact-helper comparison, and a read-only count-printing command had a parenthesis typo. Both were corrected without changing proof or verification guards; see the [setup receipt](review/setup-tool-retrieval.json) and [preseal receipts](review/preseal-tool-retrievals.json).

The immutable [acceptance manifest](acceptance/manifest.json) covers **163 artifacts** and [**77 canonical source references**](acceptance/source-map.json). Manifest SHA is `3e9dc7d0aef8feb97fd6c3e1c886ab92822014ae4012a93330649ab04f37afcb`; final SHA is `3c0138194892b54bb6b3fe89947c210f42bf226325adba001be9034919040385`; strict release SHA is `a43ea0a6b9db8bf7c6725df3e95c7b67ad947c36558a5315a58d23a1ab13dd37`. Prior archives are unchanged. The [independent accepted-archive review](review/observation-accepted-archive.json) passes all artifact/reference, live-source, inventory, receipt and preservation checks.

These are all-raw stage-zero normal substitution/stage-one application bounds on recorded field peaks, declared primitive charges, total declared resources and serialized history size. The final resource and history bounds are at most `2^(2^(7*s+9))` under the stated numerical input cap. No typing or success premise is added. Serialization time, bit runtime, native auxiliary witnesses, higher-stage arithmetic-domain compatibility and internal consistency remain open.
