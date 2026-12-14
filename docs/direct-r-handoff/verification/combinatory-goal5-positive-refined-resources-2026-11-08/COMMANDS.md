# Refined resources: verification commands

The six-module gate is **accepted**: all **60 explicit public declarations** have closed reports, with **166 closed reports** in the full build, **57 exact source files** and **58 compiled objects**. The complete recursive VM inventory equals fresh pristine `723cf2e` byte-for-byte: only inherited dependent functional extensionality remains, with no type-in-type, unsafe fixpoints or assumed positivity. See the [final result](acceptance/final.json), [public reports](acceptance/public-reports.json), [inventory](acceptance/inventory.txt) and [strict release](acceptance/release-final.json).

All **2,373 prior proof files**, original core/ZFC, vendor, configurations and HEAD/index/staged bytes are preserved. The only proof additions are the six reviewed modules; the current proof-file count is **2,379**. Dune contains exactly the approved two insertions, SHA `c284c128a5fe6af60051a180e573a882835f24447d7b1afc3ac6668c01675a70`. The existing TeX/PDF remains byte-for-byte unchanged; this gate ran no document build. [SETUP](SETUP.md) retains the initial state and authenticated cache provenance.

The pinned environment is Rocq core/runtime **9.2.0**, OCaml **4.14.2**, Dune **3.23.1**, Equations **1.3.2+9.2**, and Stdlib **9.1.0**. All Git reads use `GIT_OPTIONAL_LOCKS=0`. Focused feedback reused authenticated source/object pairs; final acceptance used a new absolute source-only build directory and no warm objects.

| Stage | Seconds | Actual session | Launch → completion | Exit |
|---|---:|---:|---|---:|
| Fresh build and public reports | 73.097800 | 47150 | `8e4882` → `4ec0f8` | 0 |
| Full recursive VM | 28.817959 | 30782 | `05952e` → `67127d` | 0 |
| Fresh pristine build | 3.013192 | 42489 | `1cb548` → `2b131b` | 0 |
| Fresh pristine VM | 6.381352 | 28966 | `aae078` → `bd6d52` | 0 |

All four actual completion objects were retrieved and their output bodies equal the retained stage results. Launch, driver completion and retrieval timestamps remain separate in the [receipt inventory](acceptance/tool-retrieval-confirmations.json). No stage receipt was lost or reconstructed. Build results were retrieved before their kernel stages. Every stage passed its source/configuration postcheck; compiled objects remained unchanged through the full kernel check. Budgets were 1,200 seconds for fresh/full kernel and 600 seconds for pristine stages, with two build jobs.

The executed stage commands were:

```sh
python3 _build/positive-refined-resources-20261108/audit-runner/seal.py --root-final-list-confirmed
python3 _build/positive-refined-resources-20261108/audit-runner/prepare.py
python3 _build/positive-refined-resources-20261108/audit-runner/authorize.py --freeze-confirmed
python3 _build/positive-refined-resources-20261108/audit-runner/run.py fresh
python3 _build/positive-refined-resources-20261108/audit-runner/run.py pristine-build
python3 _build/positive-refined-resources-20261108/audit-runner/retrieve.py pristine-build
python3 _build/positive-refined-resources-20261108/audit-runner/run.py pristine-kernel
python3 _build/positive-refined-resources-20261108/audit-runner/retrieve.py pristine-kernel
python3 _build/positive-refined-resources-20261108/audit-runner/retrieve.py fresh
python3 _build/positive-refined-resources-20261108/audit-runner/run.py kernel
python3 _build/positive-refined-resources-20261108/audit-runner/retrieve.py kernel
python3 _build/positive-refined-resources-20261108/release.py finalize > _build/positive-refined-resources-20261108/audit/finalize.stdout.log 2> _build/positive-refined-resources-20261108/audit/finalize.stderr.log
python3 _build/positive-refined-resources-20261108/release.py archive
```

The fresh and pristine builds ran independently. Exact expanded commands, timeouts, original library mappings and source hashes are retained in each `acceptance/*.command.json`. Full recursive VM used `rocq check -o -bytecode-compiler yes` with parent-before-child namespace mappings. Seal, preparation and authorization actually completed as `b370e5`, `f424da` and `ffba74`. Strict finalization `14d3bc` and archive `891258` both exited 0; [complete finalization output](acceptance/finalize.stdout.log) and [archive receipt](review/archive-tool-retrieval.json) are retained.

The [focused archive](worker-feedback/summary.json) contains **24 attempts**: nine successes and 15 failures, including one dependency-preparation failure before the compiler; there were no timeouts. Every attempt has an actual completion receipt and original session identifier. Final attempts were StageStability 04, SubstitutionOutput 02, ApplicationOutput 01, CallBounds 08, StageWork 04 and FormationBounds 05. Earlier successful FormationBounds versions and every failed source/log are retained. The [attempt inventory](worker-feedback/attempts.json), [receipt inventory](worker-feedback/tool-retrieval-inventory.json) and [source origins](runner/source-origins.json) distinguish feedback from fresh acceptance. The 780-artifact feedback manifest deduplicates sources and scripts by hash. Its receipt narrative is derived from these actual records.

Focused checks used:

```sh
python3 _build/positive-refined-resources-20261108/feedback/check.py WORKER LABEL MODULE --seconds 60
```

Successful new dependencies were supplied by explicit `--cache _build/positive-refined-resources-20261108/PEER/build/default`. FormationBounds attempt 02 lacked an authenticated peer cache and failed before compilation; the next attempt supplied that cache without weakening the guard. Production and independent sentence parsers agree on the public inventory; proof-free parser/protection fixtures and actual pinned Dune alias reachability also passed. The [source-only observation](review/source-only-ready.json) records 64 snapshot files, 14 pristine files and zero compiled objects before launch; later builds are in separate directories.

The immutable [acceptance manifest](acceptance/manifest.json) covers **233 artifacts** and [78 canonical source references](acceptance/source-map.json). Its SHA is `2f787f4fe9e8ebec3273f71404b718dcda68ac2071aa6d12864b19f58a6b5e6e`; final result SHA is `e5c14ae860714e4a2f6fc3888e433d5304984a298641eb382b42b94700f3ede7`; strict release SHA is `ddc374e333b0a029e058482ce1fe872180af7823f85dc457c1c5bff0a0b3e67f`. Prior accepted archives were not modified.

This gate proves external returned-certificate and call-count bounds, and successful-stage agreement of exact outputs, stage-erased histories and declared primitive charges. With the existing certificate checks and original typing/well-formedness premises, worker success is proved at the actual formation grade, allowing the same bounds to apply to larger conservative allowances. It does not yet bound actual peak syntax or primitive charges independently, establish all-stage arithmetic-domain compatibility, construct native witness admission, or prove internal consistency.
