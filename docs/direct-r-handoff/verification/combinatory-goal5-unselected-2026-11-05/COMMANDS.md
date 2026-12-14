# Native unselected-variable gate — accepted, 5 November 2026

Three additive modules pass [fresh acceptance](acceptance/final.json):
85 explicit public declarations are closed, with
210 total closed reports and 62
compiled/frozen/live source matches. Full recursive VM checking has exactly the
fresh pristine `723cf2ec61c737ae82ba33d2e7db44f650122b0e` assumption inventory: inherited dependent
functional extensionality only, with no unsafe entry. All 1,805 prior proof
sources, candidate hashes and HEAD/index/staged/tracked-proof diff are unchanged.
The live Dune change consists only of new module/alias entries; cumulative audit
reachability is checked with the pinned Dune.

| Stage | Seconds | Exit | Evidence |
| --- | ---: | ---: | --- |
| Pristine build | 3.371 | 0 | [Command](acceptance/pristine-build.command.json), [result](acceptance/pristine-build.result.json) |
| Pristine recursive VM | 6.626 | 0 | [Command](acceptance/pristine-kernel.command.json), [result](acceptance/pristine-kernel.result.json) |
| Fresh candidate build | 488.054 | 0 | [Command](acceptance/fresh.command.json), [result](acceptance/fresh.result.json) |
| Full recursive VM | 404.617 | 0 | [Command](acceptance/kernel.command.json), [result](acceptance/kernel.result.json) |

Each process result was retrieved separately. Kernel replay preserves all
compiled object bytes. The build uses a new absolute source-only workspace,
original namespaces and parent-first kernel load paths. No warm interfaces enter
fresh acceptance. Versions: Rocq 9.2, OCaml 4.14.2, Dune 3.23.1 and
Equations 1.3.2+9.2; [full versions](acceptance/versions.log). This checks the
complete candidate dependency closure, not whole-repository CI or unchanged
Agda/MM0 developments. All task checker sessions completed.

The recorded commands were:

```sh
python3 _build/resource-unselected-20261105/audit-runner/discover.py --reviewed-candidate-list
python3 _build/resource-unselected-20261105/audit-runner/seal.py --root-final-list-confirmed
python3 _build/resource-unselected-20261105/audit-runner/prepare.py
python3 _build/resource-unselected-20261105/audit-runner/authorize.py --freeze-confirmed
python3 _build/resource-unselected-20261105/audit-runner/run.py pristine-build
python3 _build/resource-unselected-20261105/audit-runner/retrieve.py pristine-build
python3 _build/resource-unselected-20261105/audit-runner/run.py pristine-kernel
python3 _build/resource-unselected-20261105/audit-runner/retrieve.py pristine-kernel
python3 _build/resource-unselected-20261105/audit-runner/run.py fresh
python3 _build/resource-unselected-20261105/audit-runner/retrieve.py fresh
python3 _build/resource-unselected-20261105/audit-runner/run.py kernel
python3 _build/resource-unselected-20261105/audit-runner/retrieve.py kernel
python3 _build/resource-unselected-20261105/audit-runner/final.py
python3 _build/resource-unselected-20261105/audit-runner/archive.py
```

Fresh candidate and pristine builds ran concurrently in distinct directories.
The [independent inventory reconciliation](independent-coverage-comparison.json)
records the two pre-build comparison failures: ordering by declaration kind and
constructor-kind capitalization. After explicit normalization, all 85 names and
kinds match uniquely; no source declaration or check was removed. The runner
and source snapshots were sealed before any compiler stage.

Focused checks used the unchanged pinned `tools/check-rocq-dev.sh` with exact
warm source/object pairs, for feedback only: [core](core/RESULT.md) 13.422s,
[consumers](worker-consumers/RESULT.md) 159.396s, and
[standard realization](worker-realization/RESULT.md) 66.438s, all successful
results retrieved. Realization attempt 01 reached its 180s cap during beta-proof
closure. Reusing the already-proved symbolic beta law removed large closed-term
unfolding; the statements and programs stayed unchanged. Both source versions,
logs and outcomes are retained. The [shared helper](feedback/check.py) and
[warm source references](feedback/warm-source-references.json) are archived once.
An initial warm-source archive lookup handled only source-map.json; adding the
existing older sources.json format resolved its metadata lookup failure without
changing any proof or accepted source hash.

The [note/PDF audit](note-final/audit.json) passes: 34 pages, 271 proof badges,
283 local links, clean required TeX diagnostics and visual review of pages
1,27–30,34. Build 30.364s and inspection
40.294s both exit 0 and were retrieved. Its 2,272
protected proof inputs and 1,455 document inputs are unchanged. The original
[note prelaunch failure](note-prelaunch/artifacts.json) arose when an unrelated
new self_interpreter source changed. The explicit scoped recovery retains every
original task proof, candidate, MM source and document input, and records new
concurrent files separately. It does not accept those files. External links
were not fetched. No further proof or PDF rebuild was needed.

The native clause uses genuine `Index.Lift k j i` in inverse index position;
its full constructor type has rank 12. Actual rank-13 consumers derive generation
of all eight endpoints and fold payloads. Standard witnesses agree with original
`push`/`subst_at` and the external worker, keeping the proof/stream literal and
the use log empty; original input/output scope is proved separately. There is
no target Analysis/Gen/Valid field or arbitrary Church no-junk claim.
[Next](NEXT.md): independent annotated source substitution, then general
traversal, Analysis/Valid transport, schedules, original-PTS adequacy and the
exact internal consistency target. No staging, commit or push was performed.
