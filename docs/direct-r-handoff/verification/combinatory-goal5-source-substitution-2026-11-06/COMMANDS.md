# Native annotated source substitution — commands and accepted scope

6 November 2026. The four-module proof gate is accepted under the explicit
[outside-closure concurrency reconciliation](acceptance/final.json). All
**160 public declarations are CLOSED**, with **317 total closed reports**,
**69 compiled/frozen/live source matches** and **70 unchanged compiled objects**
(the extra object is the generated audit). The complete recursive VM inventory
matches fresh pristine exactly. This is acceptance of this source closure;
it does not accept the concurrent edit described below.

## Exact mathematical scope

| Module | Public declarations | Constructed result |
| --- | ---: | --- |
| `ResourceSourceSubstitution` | 44 | Independent `Subst k v M M′`, with current replacement `v`; six actual constructor programs for sort, selected/other variable, product, annotated lambda and application. |
| `ResourceSourceSubstitutionConsumers` | 28 | Source/target Gen4 by native folds, and an actual output-extraction fold rebuilding constructor payloads. |
| `ResourceSourceSubstitutionRealization` | 79 | Typed witnesses for every original annotated term; arbitrary-cutoff agreement with ORIGINAL `subst_at`, typed generation/extraction applications and exact standard output beta equations. |
| `ResourceSourceSubstitutionCoverage` | 9 | Original native scope witnesses at the actual computed standard output, plus agreement with successfully decoded raw substitution. |

The relation has a U4-valued motive and its fibres are U14. Leaf constructor complete
types are U14; recursive constructor and generation/extraction complete types
are U15. Selected replacement syntax is returned without recursively traversing
it. Both binder annotations are transformed at the current cutoff/replacement;
bodies use an actual successor and zero-cutoff lift of that replacement.
Numeral, index, lift and generation certificates are independent input guards.
In the selected clause, Gen4(v) is an input guard and the result is that same v;
no generation of a separately computed output is assumed. No scope, Analysis
or Valid result field is added to the driver.

Generation applies to the indexed source/output for arbitrary supplied driver
evidence. Extraction computes from constructor payloads; its agreement with the
output index is proved on the constructed standard witnesses, without arbitrary
Church no-junk or eta. Scope is constructed separately from the existing native
scope witness for ORIGINAL `subst_at`, transported along the actual fold's beta
equality and `down_quote_beta`. This supplies standard-input scope, not a
uniform arbitrary-inhabitant scope transformer or generation-to-scope theorem.
General resource-proof traversal, target Analysis/forward Valid, original-PTS
adequacy, Bottom separation and internal consistency remain open.

The [necessity/reuse review](NECESSITY.md) explains why annotation and certificate
traversal obligations are needed for this route but need not be separate
modules. It records the reuse of actual index/lift/scope operations and the
omitted, uncompiled old-replacement scope adapter. The [next contract](NEXT.md)
combines general native Walk/Arguments with its semantic motive and forward
same-U1 Valid obligations.

## Focused feedback and preserved attempts

The unchanged pinned `tools/check-rocq-dev.sh` ran inside isolated source-only
feedback workspaces with `-time`, a 180s process bound and exact warm dependency
source/object pairs. These were incremental feedback, not fresh acceptance.
The shared [helper](feedback/check.py) has SHA256
`4ad47d06a3d72ea1655a59c5cd657bf159938c1b3c895e9e4f53f5c431211085`.
Each worker retains actual source/configuration versions, command/environment,
stdout, exit, launch/completion and separate retrieval records. Source/script
versions are stored once per hash or referenced at verified canonical paths;
compiled caches are not archived.

| Worker | Final stage | Seconds | Exit / explicit CLOSED reports |
| --- | --- | ---: | --- |
| [Core](core/RESULT.md) | [01](core/checks/01/result.json) | 65.897777 | 0 / 6 |
| [Consumers](worker-consumers/RESULT.md) | [02](worker-consumers/checks/02/result.json) | 41.946552 | 0 / 4 |
| [Realization](worker-realization/RESULT.md) | [15](worker-realization/checks/15/result.json) | 75.616027 | 0 / 5 |
| [Coverage](coverage/RESULT.md) | [01](coverage/checks/01/result.json) | 0.987706 | 0 / 4 |

Core and coverage passed their first attempts. Consumers01 failed in0.305363s
on an unannotated Boolean parameter; its diagnostic and source remain retained.
All **15 realization attempts** are preserved:

| Stage | Process seconds | Exit |
| --- | ---: | ---: |
| [01](worker-realization/checks/01/result.json) | 0.321007 | 1 |
| [02](worker-realization/checks/02/result.json) | 0.345937 | 1 |
| [03](worker-realization/checks/03/result.json) | 180.116271 | 124 |
| [04](worker-realization/checks/04/result.json) | 24.417442 | 1 |
| [05](worker-realization/checks/05/result.json) | 30.563288 | 1 |
| [06](worker-realization/checks/06/result.json) | 47.273230 | 1 |
| [07](worker-realization/checks/07/result.json) | 107.092671 | 1 |
| [08](worker-realization/checks/08/result.json) | 180.093265 | 124 |
| [09](worker-realization/checks/09/result.json) | 46.449710 | 1 |
| [10](worker-realization/checks/10/result.json) | 46.348243 | 1 |
| [11](worker-realization/checks/11/result.json) | 49.218611 | 1 |
| [12](worker-realization/checks/12/result.json) | 49.357733 | 1 |
| [13](worker-realization/checks/13/result.json) | 141.155951 | 1 |
| [14](worker-realization/checks/14/result.json) | 135.169418 | 1 |
| [15](worker-realization/checks/15/result.json) | 75.616027 | 0 |

Exit124 means the actual180s cap expired. Realization03 timed out during eager
constructor endpoint conversion;08 timed out during proof replay after a
successful tactic computation. Stage07's internal fuel exhaustion is a failed
proof attempt, not acceptance. The later checked implementation uses explicit
symbolic named-spine beta contractions, retaining annotations and avoiding an
eta/evaluator-fuel premise. Ordinary elaboration and endpoint fixes, including
13/14, remain visible in their original logs. The [worker result](worker-realization/RESULT.md)
distinguishes internal tactic measurements from whole-process timings.

The actual final focused command/environment is in
[realization15/command.json](worker-realization/checks/15/command.json):

```sh
bash /Users/akuklev/air/pts-rk/_build/resource-source-subst-20261106/realization/workspace/tools/check-rocq-dev.sh theories/self_consistency/ResourceSourceSubstitutionRealization.vo
```

It used `PTSRK_DEV_BUILD_DIR` and `PTSRK_DEV_LOG_DIR` under that worker,
`DIRECT_R_STAGE_SECONDS=180` and `DIRECT_R_JOBS=1`. The four immutable source
bundles are [core1](core/frozen-core1.json),
[consumers1](worker-consumers/frozen-consumers1.json),
[realization1](worker-realization/frozen-realization1.json) and
[coverage1](coverage/frozen-coverage1.json).

## Fresh build, complete kernel and pristine comparison

The [sealed original runner](runner/runner-hashes.json), exact dependency
inventory, [independent public enumeration](independent-public-review.json) and
[name/kind comparison](review/final-inventory/comparison.json) cover all160
explicit declarations, including `HeadArguments`, `head_nil` and `head_cons`.
Generated induction principles are included in recursive kernel checking.
The [pinned cumulative-alias fixture](review/dune-alias-v2/result.json) and exact
insertion-only registration check preserve the earlier audit targets and all
four new targets. The previous five-module fixture is historical evidence;
the actual accepted list contains four modules. Preparatory runner README
status describes its pre-execution snapshot, not the final result here.

Actual orchestration, from repository root:

```sh
python3 _build/resource-source-subst-20261106/audit-runner/seal.py --root-final-list-confirmed
python3 _build/resource-source-subst-20261106/audit-runner/prepare.py
python3 _build/resource-source-subst-20261106/audit-runner/authorize.py --freeze-confirmed
python3 _build/resource-source-subst-20261106/audit-runner/run.py fresh
python3 _build/resource-source-subst-20261106/audit-runner/run.py pristine-build
python3 _build/resource-source-subst-20261106/audit-runner/retrieve.py pristine-build
python3 _build/resource-source-subst-20261106/audit-runner/run.py pristine-kernel
python3 _build/resource-source-subst-20261106/audit-runner/retrieve.py pristine-kernel
python3 _build/resource-source-subst-20261106/audit-runner/retrieve.py fresh
python3 _build/resource-source-subst-20261106/audit-runner/run.py kernel
```

Fresh and pristine builds ran independently. Full kernel replay started only
after fresh completion/retrieval; pristine replay followed its own build.
The fresh snapshot contained sources only, with no cached objects. The exact
commands are [fresh](acceptance/fresh.command.json),
[kernel](acceptance/kernel.command.json),
[pristine build](acceptance/pristine-build.command.json) and
[pristine kernel](acceptance/pristine-kernel.command.json). The main kernel used
`rocq check -o -bytecode-compiler yes`, parent-first original namespace paths,
and the complete generated audit, without recursion-skipping flags.

| Stage | Seconds | Checker exit | Original postcheck |
| --- | ---: | ---: | --- |
| Fresh source-only build | 620.058329 | 0 | Pass |
| Full recursive VM | 545.164064 | 0 | Global preservation failed; wrapper exit1, explicitly reconciled below |
| Fresh pristine build | 3.434801 | 0 | Pass |
| Fresh pristine VM | 6.625597 | 0 | Pass |

Limits were2400s for fresh/main kernel and600s for each pristine stage, jobs2.
The actual pinned [tool inventory](acceptance/versions.log) is Rocq9.2.0,
Stdlib9.1.0, Equations1.3.2+9.2, OCaml4.14.2 and Dune3.23.1. The pristine commit
is `723cf2ec61c737ae82ba33d2e7db44f650122b0e`. The full
[kernel inventory](acceptance/inventory.txt) equals
[pristine](acceptance/pristine-inventory.txt): inherited dependent functional
extensionality only, no type-in-type, unsafe fixpoint or assumed positivity.

Fresh completed at01:14:07.350779Z and was officially retrieved at01:14:13.085778Z.
Kernel ran01:14:13.318637–01:23:18.480582Z. Its terminal tool result was observed
by01:23:18.583800Z; an exact tool-return timestamp was not separately captured.
The [terminal observation](acceptance/preservation-diagnosis/terminal-tool-retrieval.json)
and failed official retrieval are distinct from
[scoped reconciliation retrieval](acceptance/kernel.retrieval-reconciled.json)
at01:32:53.179843Z. No successful original retrieval record was fabricated.
All checker sessions are complete; unexplained observation gaps are not
attributed to compiler time. The optional process-status probe was denied by
the sandbox and is recorded in [progress observations](acceptance/progress.jsonl).

## Preserved global failure and explicit scoped acceptance

The original global preservation guard **failed and remains failed** in
[kernel.result.json](acceptance/kernel.result.json). During replay, unrelated
`theories/self_consistency/InternalReplacement.v` changed from baseline
`954deba065f0141e80efae59d6caf71017535f8a77e2c5509a428ba7c6bd10d7`
to observed
`038dc0112ed53e2b7bbc71517cfcb36a88caefa2233250306048bd1b522f19cc`.
Its observed modification time was01:22:59.649534Z. The official retrieval
script correctly refused on the same guard. The original sealed scripts,
outputs, failure, [literal diff](acceptance/preservation-diagnosis/baseline-to-live.diff),
and [retrieval diagnostic](acceptance/preservation-diagnosis/official-retrieval-reproduced.json)
remain unchanged.

The file is absent from all69 frozen/compiled sources, all70 objects and the
actual import graph. Every audited source/object stayed exact. All other
**1,807 prior proof files** remained unchanged. HEAD, index and staged diff
matched their original hashes; the tracked-proof diff matched exactly when
excluding only this file, whose baseline equals both HEAD and index. The
[independent concurrency review](review/independent-concurrency/concurrency-review.json)
confirmed those facts and the complete pristine-inventory equality.

Root authorized the separate [reconciliation runner](reconciliation-runner/README.md),
bound to that review and an immutable new runner manifest. It retained every
in-scope source, object, public-coverage, kernel, pristine and registration gate.
It did not edit CI/the old runner, restore another developer's source, accept
the outside edit, or skip/repeat a proof check. Actual final commands were:

```sh
python3 _build/resource-source-subst-20261106/reconciliation-runner/reconcile.py --review
python3 _build/resource-source-subst-20261106/reconciliation-runner/reconcile.py --finalize --root-approved
python3 _build/resource-source-subst-20261106/reconciliation-runner/archive.py --root-approved
```

The [accepted final record](acceptance/final.json) expressly sets
`original_global_preservation_passed=false` and
`all_prior_proofs_unchanged=false`, recording1807 unchanged plus one observed
outside-closure edit. The 29 additional concurrent self-interpreter files
reported there are also outside this audit; later versions/additions carry no
acceptance or stability claim. This is not a claim that all1808 baseline files
were preserved. The [archive manifest](acceptance/manifest.json) verifies136
artifacts; [source-map.json](acceptance/source-map.json) resolves every canonical
source/configuration reference without copying compiled caches.

## Note/PDF validation

The separate [note/PDF audit](note-final/audit.json) passes:34 pages,271 proof
badges (64 Rocq,207 Agda),283 verified local targets among303 links, and actual
visual inspection of pages1,27–30,34. All pages render; required TeX diagnostics
are clean. The new paragraph distinguishes generation for arbitrary relation
witnesses from standard output/index agreement and computed scope. The next
traversal and semantic transport can be constructed together.

Build31.215140s and inspection40.060105s both exit0 and were retrieved. All2275
protected proof files (1807 prior,4 candidates,464 Combinatory MM inputs) and
1455 document inputs remain unchanged. The recorded InternalReplacement edit
and nonbaseline self-interpreter files are outside these inputs and are only
observed. Prior note-runner versions and its explicit scoped adaptation are
retained; no content, rendering, badge, link or visual check was removed.
External URLs were not fetched. The72-artifact note archive verifies.

```sh
python3 _build/resource-source-subst-20261106/note/prepare.py --final-acceptance-confirmed
python3 _build/resource-source-subst-20261106/note/run.py
python3 _build/resource-source-subst-20261106/note/retrieve.py build
python3 _build/resource-source-subst-20261106/note/inspect.py
python3 _build/resource-source-subst-20261106/note/retrieve.py inspect
python3 _build/resource-source-subst-20261106/note/finalize.py
```

All task compiler and document-check sessions completed and their results were
retrieved. No staging, commit or push was performed. Unchanged Agda/MM0 builds
and whole-repository CI were not rerun. Internal consistency remains open;
[NEXT.md](NEXT.md) records the first remaining native semantic obligation.
