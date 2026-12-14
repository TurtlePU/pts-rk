# Certificate descent and bounded weak-head termination

7 November 2026. [Fresh acceptance](acceptance/final.json) and the
[strict release](acceptance/release-final.json) pass. This checks the actual
45-source dependency closure, not full repository CI. No staging, commit or
push occurred; all checker sessions completed and their results were retrieved.

## Result and scope

`ResourceSubstitutionDescent.walk_mass` charges the actual unused suffix on
the left of a full certificate-tree size inequality. Its
`contract_beta_decreases` proves strict size descent for every actual successful
root rewrite, without acceptance. `ResourceHeadTermination.proof_step_decreases`
extends this to function-spine rewriting. `accepted_whnf` then constructs a
successful run of the original evaluator with fuel `code_size input`, an actual
computed schedule, and an accepted endpoint at the same resource classifier
with context permutation. `accepted_probe_refutes_bottom` applies the prior
original-typing separation criterion. None uses original strong normalization.

These are external operational theorems. Original-typing resource admission,
native internal termination/soundness, and the exact consistency inhabitant
remain open. The measure counts certificate-tree nodes and head steps, not
original proof bits, changing source size, or machine time. The
[reassessment](ROADMAP.md) and [next coverage pilot](NEXT-COVERAGE-PILOT.md)
give the revised dependency order and explicit next contract.

## Focused feedback

The unchanged pinned driver ran through the authenticated helper:

```sh
python3 _build/resource-roadmap-20261107/feedback/check.py WORKER LABEL MODULE --seconds 60
```

Explicit successful peer caches supplied missing dependencies. These warm
checks are incremental feedback only; no warm object entered fresh acceptance.
[Setup](SETUP.md), [all attempts](worker-feedback/attempts.json),
[source/script versions](worker-feedback/version-map.json) and
[actual retrievals](worker-feedback/tool-retrieval-inventory.json) are retained.

| Worker | Attempt | Exit | Seconds |
|---|---:|---:|---:|
| unchanged HeadReduction | 01 | 0 | 0.938155 |
| unchanged ComputedHead | 01 | 0 | 0.942241 |
| Descent | 01 | 0 | 0.850261 |
| Termination | 01 | 1 | 0.237298 |
| Termination | 02 | 1 | 0.249550 |
| Termination | 03 | 1 | 0.308569 |
| Termination | 04 | 1 | 0.291787 |
| Termination | 05 | 0 | 0.918187 |

The four elaboration failures and exact source versions remain archived.
Final sources have 10 public declarations: one definition and nine theorems/
lemmas/corollaries. The feedback archive has 262 artifacts. There were no
timeouts. The pinned environment is Rocq core/runtime 9.2.0 (banner 9.2),
OCaml 4.14.2, Dune 3.23.1, Equations 1.3.2+9.2 and Stdlib 9.1.0.

## Fresh acceptance

The reviewed runner was sealed and prepared source-only, then root confirmed
the exact snapshot. The actual stage commands were:

```sh
python3 _build/resource-roadmap-20261107/audit-runner/authorize.py --freeze-confirmed
python3 _build/resource-roadmap-20261107/audit-runner/run.py fresh
python3 _build/resource-roadmap-20261107/audit-runner/run.py pristine-build
python3 _build/resource-roadmap-20261107/audit-runner/run.py pristine-kernel
python3 _build/resource-roadmap-20261107/audit-runner/run.py kernel
python3 _build/resource-roadmap-20261107/release.py finalize
python3 _build/resource-roadmap-20261107/release.py archive
```

Fresh and pristine builds ran independently. Each kernel stage started after
the corresponding build's actual completion was retrieved. Full argv,
absolute fresh Dune directories, timestamps, exits, timeout budgets, logs,
source hashes and separate tool receipts are retained below.

| Stage | Exit | Seconds | Evidence |
|---|---:|---:|---|
| source-only fresh build | 0 | 56.558975 | [result](acceptance/fresh.result.json), [retrieval](acceptance/fresh.retrieved.json) |
| complete recursive VM | 0 | 23.183324 | [result](acceptance/kernel.result.json), [retrieval](acceptance/kernel.retrieved.json) |
| fresh pristine build | 0 | 3.026720 | [result](acceptance/pristine-build.result.json), [retrieval](acceptance/pristine-build.retrieved.json) |
| pristine recursive VM | 0 | 6.401497 | [result](acceptance/pristine-kernel.result.json), [retrieval](acceptance/pristine-kernel.retrieved.json) |

All 10 exhaustive public reports are closed (118 total reports); all 45 source
versions and 46 objects match the frozen/live inputs, unchanged after kernel
checking. The complete inventory equals fresh pristine commit
`723cf2ec61c737ae82ba33d2e7db44f650122b0e`: inherited dependent functional
extensionality only, no type-in-type, unsafe fixpoints or assumed positivity.
The strict release preserves all 2330 prior proof files, core/ZFC, current
configuration and HEAD/index/staged state; outside delta is zero.
The accepted registration is exactly two module lines and the additional
cumulative audit alias. [Archive manifest](acceptance/manifest.json):
132 artifacts, 65 canonical source references.

## Note and continuity

The separate [document audit](note-final/audit.json) passes build 28.784663s
and inspection 37.746549s, both actually retrieved. The 34-page PDF retains
271 badges (64 Rocq/207 Agda), 283 local targets among 303 links and the full
three-page MM0 appendix. Changed pages 29–31 and the required adjacent/appendix
pages were visually checked; root also inspected the quantitative theorem on
page 29. Remote URL reachability was not checked. All 2332 proof files were
preserved. Document archive: 53 artifacts and three canonical references.

Two new proof modules, their registration, revised roadmap/handoff and the
note/PDF remain uncommitted. The first remaining task is the concrete
source-coverage pilot; internal consistency has not been proved.
