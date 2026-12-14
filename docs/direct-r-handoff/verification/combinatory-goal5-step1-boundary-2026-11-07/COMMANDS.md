# Step 1 boundary: commands and acceptance

[Final acceptance](acceptance/final.json) passed on 2026-11-07. The five additive
modules have **95 explicitly requested public assumption reports**, each closed
and printed exactly once; the fresh log contains **292 closed reports in total**.
The independently inventoried scope is:

| Module | Public declarations |
| --- | ---: |
| `LowValidityNormalForms` | 4 |
| `LowValidityBoundary` | 18 |
| `ResourceAnalysisIndexSeparation` | 38 |
| `ResourceSubstitutionLowValidityExample` | 26 |
| `ResourceSubstitutionReentryBoundary` | 9 |

The source-only fresh build compiled **90 source modules and 91 objects**,
including the generated audit. Its 85 pre-existing dependencies match the task
baseline exactly. Full recursive VM checking passed, and its
[inventory](acceptance/inventory.txt) exactly matches the
[fresh pristine inventory](acceptance/pristine-inventory.txt) at revision
`723cf2ec61c737ae82ba33d2e7db44f650122b0e`: the sole listed axiom is upstream
`Stdlib.Logic.FunctionalExtensionality.functional_extensionality_dep`; no
type-in-type, unsafe fixpoints or assumed positivity is reported. This imported
inventory is distinct from the 95 closed public reports.

## Commands executed

Commands ran from `/Users/akuklev/air/pts-rk`, using pinned Rocq 9.2.0,
OCaml 4.14.2, Dune 3.23.1, Equations 1.3.2+9.2 and Stdlib 9.1.0. The frozen
[runner](runner/runner-hashes.json) and each command record retain complete
arguments, namespace mappings, paths and limits.

```sh
python3 _build/resource-step1-20261107/audit-runner/seal.py
python3 _build/resource-step1-20261107/audit-runner/prepare.py
python3 _build/resource-step1-20261107/audit-runner/authorize.py --freeze-confirmed
python3 _build/resource-step1-20261107/audit-runner/run.py fresh
python3 _build/resource-step1-20261107/audit-runner/run.py pristine-build
python3 _build/resource-step1-20261107/audit-runner/retrieve.py pristine-build
python3 _build/resource-step1-20261107/audit-runner/run.py pristine-kernel
python3 _build/resource-step1-20261107/audit-runner/retrieve.py pristine-kernel
python3 _build/resource-step1-20261107/audit-runner/retrieve.py fresh
python3 _build/resource-step1-20261107/audit-runner/run.py kernel
python3 _build/resource-step1-20261107/audit-runner/retrieve.py kernel
python3 _build/resource-step1-20261107/audit-runner/final.py
python3 _build/resource-step1-20261107/audit-runner/archive.py
```

Fresh and pristine builds were launched independently. Each kernel stage began
only after its corresponding build completed and its tool result was retrieved.
The fresh/kernel limits were 4800 seconds from their initial launch; pristine
limits were 600 seconds. All four stages passed their preservation postchecks.
Seconds below are rounded; JSON records retain full elapsed values and separate
launch, process completion and retrieval timestamps. All actual tool results
were retrieved, as recorded in [tool observations](acceptance/tool-observations.json).

| Stage | Seconds | Exit | Tool session | Exact evidence |
| --- | ---: | ---: | ---: | --- |
| `fresh` | 1643.763320 | 0 | 83144 | [command](acceptance/fresh.command.json), [result](acceptance/fresh.result.json), [retrieval](acceptance/fresh.retrieved.json) |
| `kernel` | 2133.048297 | 0 | 69651 | [command](acceptance/kernel.command.json), [result](acceptance/kernel.result.json), [retrieval](acceptance/kernel.retrieved.json) |
| `pristine-build` | 3.278437 | 0 | 46821 | [command](acceptance/pristine-build.command.json), [result](acceptance/pristine-build.result.json), [retrieval](acceptance/pristine-build.retrieved.json) |
| `pristine-kernel` | 6.740784 | 0 | 90320 | [command](acceptance/pristine-kernel.command.json), [result](acceptance/pristine-kernel.result.json), [retrieval](acceptance/pristine-kernel.retrieved.json) |

No warm objects were copied into the fresh source snapshot. The 97-file snapshot
was frozen after review with zero compiled artifacts, and all 91 resulting
object hashes were unchanged through kernel checking and finalization. The
original library names and parent-before-child `-Q` mappings were retained.

## Focused feedback

All **21 compiler attempts** are retained: **15 errors, one timeout and five
final passes**. The final passes total 16.531747 seconds. These incremental checks
used `tools/check-rocq-dev.sh` through the focused wrapper, with exact matching
source/object cache pairs and Rocq `-time`; they are feedback, not fresh audit
evidence. Each command record gives the wrapper, compiler arguments, environment
and source hash. [Attempt inventory](worker-feedback/attempts.json),
[version map](worker-feedback/version-map.json) and per-worker tool-retrieval
records preserve the attempts without duplicating source versions.

| Attempt | Exit/outcome | Seconds | Exact evidence |
| --- | --- | ---: | --- |
| `normal-forms/01` | 1 (error) | 0.411872 | [command](worker-feedback/normal-forms/checks/01/command.json), [result](worker-feedback/normal-forms/checks/01/result.json) |
| `normal-forms/02` | 0 (pass) | 0.332979 | [command](worker-feedback/normal-forms/checks/02/command.json), [result](worker-feedback/normal-forms/checks/02/result.json) |
| `boundary/01` | 1 (error) | 0.293519 | [command](worker-feedback/boundary/checks/01/command.json), [result](worker-feedback/boundary/checks/01/result.json) |
| `boundary/02` | 1 (error) | 0.347273 | [command](worker-feedback/boundary/checks/02/command.json), [result](worker-feedback/boundary/checks/02/result.json) |
| `boundary/03` | 1 (error) | 0.330596 | [command](worker-feedback/boundary/checks/03/command.json), [result](worker-feedback/boundary/checks/03/result.json) |
| `boundary/04` | 1 (error) | 0.293972 | [command](worker-feedback/boundary/checks/04/command.json), [result](worker-feedback/boundary/checks/04/result.json) |
| `boundary/05` | 0 (pass) | 0.592374 | [command](worker-feedback/boundary/checks/05/command.json), [result](worker-feedback/boundary/checks/05/result.json) |
| `separator/01` | 1 (error) | 0.427521 | [command](worker-feedback/separator/checks/01/command.json), [result](worker-feedback/separator/checks/01/result.json) |
| `separator/02` | 1 (error) | 0.392799 | [command](worker-feedback/separator/checks/02/command.json), [result](worker-feedback/separator/checks/02/result.json) |
| `separator/03` | 124 (timeout) | 90.195239 | [command](worker-feedback/separator/checks/03/command.json), [result](worker-feedback/separator/checks/03/result.json) |
| `separator/04` | 1 (error) | 10.784575 | [command](worker-feedback/separator/checks/04/command.json), [result](worker-feedback/separator/checks/04/result.json) |
| `separator/05` | 0 (pass) | 10.940683 | [command](worker-feedback/separator/checks/05/command.json), [result](worker-feedback/separator/checks/05/result.json) |
| `low-example/01` | 1 (error) | 0.927457 | [command](worker-feedback/low-example/checks/01/command.json), [result](worker-feedback/low-example/checks/01/result.json) |
| `low-example/02` | 1 (error) | 0.884483 | [command](worker-feedback/low-example/checks/02/command.json), [result](worker-feedback/low-example/checks/02/result.json) |
| `low-example/03` | 1 (error) | 0.910446 | [command](worker-feedback/low-example/checks/03/command.json), [result](worker-feedback/low-example/checks/03/result.json) |
| `low-example/04` | 1 (error) | 0.901917 | [command](worker-feedback/low-example/checks/04/command.json), [result](worker-feedback/low-example/checks/04/result.json) |
| `low-example/05` | 0 (pass) | 1.393767 | [command](worker-feedback/low-example/checks/05/command.json), [result](worker-feedback/low-example/checks/05/result.json) |
| `reentry-boundary/01` | 1 (error) | 0.799887 | [command](worker-feedback/reentry-boundary/checks/01/command.json), [result](worker-feedback/reentry-boundary/checks/01/result.json) |
| `reentry-boundary/02` | 1 (error) | 2.133204 | [command](worker-feedback/reentry-boundary/checks/02/command.json), [result](worker-feedback/reentry-boundary/checks/02/result.json) |
| `reentry-boundary/03` | 1 (error) | 2.622462 | [command](worker-feedback/reentry-boundary/checks/03/command.json), [result](worker-feedback/reentry-boundary/checks/03/result.json) |
| `reentry-boundary/04` | 0 (pass) | 3.271944 | [command](worker-feedback/reentry-boundary/checks/04/command.json), [result](worker-feedback/reentry-boundary/checks/04/result.json) |

The separator's attempt 03 timeout at 90.195239 seconds remains in the evidence;
it was not replaced by its later pass. A separate
[pre-freeze infrastructure self-test failure](worker-feedback/review/draft-tests/initial-policy-failure.json)
compared a global Git listing with a scoped baseline. It was corrected by
replaying the baseline's exact recorded Git command, retaining raw-index and
staged-diff guards; no proof compiler was launched by that self-test.

## Preservation and scope

The final checks preserve the **2318-proof task baseline**, original core and
ZFC bytes, HEAD, raw index and staged diff. The authorized Dune change consists
of the five module registrations and the new cumulative audit registration;
[registration review](review/registration-check.json) and
[exact insertion diff](review/live-dune-insertion.diff) record it. All outside
proof observations were unchanged. Existing user changes were preserved.

The [acceptance manifest](acceptance/manifest.json) verifies **129 artifacts**;
its [source map](acceptance/source-map.json) verifies **111 canonical source
references**. The [focused manifest](worker-feedback/manifest.json) verifies
**661 artifacts**. Existing accepted source versions are referenced by exact
hash rather than copied again; generated build caches are not in these archives.

This gate proves the [concrete re-entry obstruction](BLOCKER.md): raw native
source Analysis plus unchanged U1-valued Valid cannot in general recover the
required same-classifier target Analysis. The counterexample uses the
well-formed open context with low Bottom; it is not a closed accepted-input
counterexample. Independent compatible Inputs and external accepted-input
substitution remain valid. Step 1 is **not complete**: a revised invariant with
independently derived certificate coherence, or lower-rank observations at the
actual target classifier, must first pass this counterexample. Standard worker
realization alone cannot remove the obstruction. Original all-six-rule internal
soundness and the exact closed `J(NAT(C))` inhabitant with Hilbert/MM0 transport
remain afterward.

The separate [note/PDF audit](note-final/audit.json) records a 29.156342-second
build and 38.361714-second inspection: 34 pages, 271 proof badges and all 283 local
link targets verified. It is document evidence, not proof acceptance. This scoped
gate does not claim a repository-wide CI, Agda or MM0 rerun; no files were staged,
committed or pushed.
