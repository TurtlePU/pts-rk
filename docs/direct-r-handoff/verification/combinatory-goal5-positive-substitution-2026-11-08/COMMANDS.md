# Stage-zero substitution: commands and evidence

[Fresh acceptance](acceptance/final.json) passes: 401 explicit public reports
closed (641 total), 91 exact source inputs and 92 objects. Complete recursive
checking and the exact fresh-pristine inventory comparison pass. Focused results
remain separate development feedback.

## Frozen scope and toolchain

Twelve additions, 91 exact source inputs and 401 explicit declarations are
frozen. The twelve module insertions and cumulative `positive-substitution-audit`
alias are the complete Dune delta. The strict release guard preserves all 2346
prior proofs, 14 configurations, original core/ZFC and HEAD/index/staged state.
There are 2358 current proof files. This is dependency-closure acceptance, not
full repository CI.

Pinned toolchain: Rocq/coq-core 9.2.0 (banner 9.2), Equations 1.3.2+9.2,
Stdlib 9.1.0, OCaml 4.14.2 and Dune 3.23.1. Exact version commands and output
are in the audit version log.

## Final focused checks

Each final check has a matching immutable source version, a passing postcheck,
and an actually retrieved successful tool result. These checks used authenticated
dependency caches.

| Module | Seconds | Exact result |
| --- | ---: | --- |
| `NamedDependentInstantiation` | 0.245832 | [dependent-instantiation/02](worker-feedback/dependent-instantiation/checks/02/result.json) |
| `PositiveNormalizationGuardedPreservation` | 0.525601 | [guarded-preservation/02](worker-feedback/guarded-preservation/checks/02/result.json) |
| `PositiveNormalizationLiftTrace` | 706.666411 | [lift-trace/02](worker-feedback/lift-trace/checks/02/result.json) |
| `PositiveNormalizationSubstitutionHistory` | 0.476718 | [substitution-history/07](worker-feedback/substitution-history/checks/07/result.json) |
| `PositiveNormalizationSubstitutionBounds` | 0.586040 | [substitution-bounds/03](worker-feedback/substitution-bounds/checks/03/result.json) |
| `PositiveNormalizationLiftEndpoints` | 515.496108 | [lift-endpoints/03](worker-feedback/lift-endpoints/checks/03/result.json) |
| `PositiveNormalizationLiftRealization` | 78.605382 | [lift-realization/15](worker-feedback/lift-realization/checks/15/result.json) |
| `PositiveNormalizationNativeSubstitution` | 1290.412006 | [native-substitution/06](worker-feedback/native-substitution/checks/06/result.json) |
| `PositiveNormalizationSubstitutionValidity` | 468.711929 | [substitution-validity/02](worker-feedback/substitution-validity/checks/02/result.json) |
| `PositiveNormalizationSubstitutionRealization` | 198.988106 | [substitution-realization/13](worker-feedback/substitution-realization/checks/13/result.json) |
| `PositiveNormalizationSubstitutionEndpoints` | 1082.103557 | [substitution-endpoints/02](worker-feedback/substitution-endpoints/checks/02/result.json) |
| `PositiveNormalizationSubstitutionOperations` | 687.245988 | [substitution-operations/04](worker-feedback/substitution-operations/checks/04/result.json) |

All [64 focused attempts](worker-feedback/attempts.json) and their exact
[source/script versions](worker-feedback/version-map.json) are retained.
[Tool-retrieval inventory](worker-feedback/tool-retrieval-inventory.json) distinguishes
actual results from truthful persisted-result recovery. Earlier LiftRealization01
and NativeSubstitution03 recovery limitations remain explicit; the latter was
a failed attempt. LiftRealization05 retains its timeout and failed postcheck.
All final successful sources have actual completion receipts.

Core04/05 retained 900.129s/1800.112s timeouts. Core06 replaces repeated large
payload normalization by typed family reuse and structural assembly, with the
final U4 motive. Endpoint01 timed out during Qed after all eight calculations;
its unchanged-source 1800s retry passed. Operations02/03 closed the large
proofs before two late elaboration failures; Operations04 makes Boolean/kind
specialization explicit. Validity01/Operations01 were preparation-only cache
provenance failures, with no proof compiler launched.

## Fresh stages

The source-only snapshot was checked independently before authorization.
No `.vo`, `.vos`, `.vok`, `.vio` or `.glob` existed in either source tree.
The main build uses a fresh absolute Dune directory, with two jobs, a 7200s
compilation bound and 9600s complete-recursive-VM bound. Pristine stages use
600s bounds. Each completed process is retrieved before its dependent stage.

The actual stage invocations are:

```sh
python3 _build/positive-substitution-20261108/audit-runner/run.py fresh
python3 _build/positive-substitution-20261108/audit-runner/run.py kernel
python3 _build/positive-substitution-20261108/audit-runner/run.py pristine-build
python3 _build/positive-substitution-20261108/audit-runner/run.py pristine-kernel
```

Each stage retains its full `opam exec -- timeout ...` argv, environment,
launch/completion times, elapsed time and exit in its command/result records.
Fresh and pristine-build may run independently; each recursive stage waits for
its successful build and actual retrieval. The complete recursive check uses
`rocq check -o -bytecode-compiler yes`; no dependency or generated declaration
is excluded. Exhaustive reports cover every explicit declaration.

Pristine build and recursive VM pass in 3.027747s and 6.247916s (both exit 0),
with actual completion receipts 518a1e and 124f96. The pristine inventory
contains only inherited dependent functional extensionality, without unsafe
entries. Main fresh compilation passes in 4029.285779s (exit 0, postcheck pass).
Complete recursive VM checking passes in 3284.175795s (exit 0, postcheck pass),
with all 92 objects unchanged and outside delta zero. Its complete inventory
exactly equals pristine 723cf2e: inherited dependent functional extensionality
only, no type-in-type, unsafe fixpoint or assumed positivity.

The main kernel process ran from 04:13:59.395249Z to 05:08:43.580732Z; root
retrieved actual session 53717 as chunk 1b7271, then recorded retrieval with
`retrieve.py kernel` (c082d2). [Actual tool receipts](acceptance/tool-sessions.json),
[progress polls](acceptance/root-kernel-tool-polls.jsonl) and the
[kernel receipt](acceptance/kernel.original-tool-retrieval.json) retain the
separate launch, process completion and actual retrieval events.

The original fresh process completed at 04:11:58.704267Z. Root retrieved its
durable result at 04:12:52Z (actual recovery tool receipt d556e6), independently
read all 401 public reports (5d09da), and recorded recovery before launching
the full-recursive stage. The original owner completion-tool receipt was subsequently confirmed: actual
83686 -> 1aca29, exit 0, followed immediately by observation 74f4dc at
04:11:59.304108Z. Its later receipt-writing time is not substituted for the
retrieval event. Both original retrieval and root recovery preceded the next
stage. The gap in monitoring records, an additional untimed owner poll, and
the failed cross-agent status poll are retained explicitly; no cause or
compiler slowdown is inferred.

## Retained preparation repair

The initial source-only freeze passed source/inventory checks, but the unchanged
strict release guard rejected a missing `proposed_sha256` metadata field.
[V1 evidence](preparation-revisions/v1/manifest.json) retains the exact old seal,
metadata and failure; its complete source-only tree remains in the scratch
preparation-revisions directory. V2 adds only that required registration hash.
All scripts, source/pristine snapshot manifests and proofs are unchanged. Root
rechecked the new freeze and strict release before authorization. No compiler
was launched for V1 and no verification rule was relaxed.

The unchanged `release.py finalize` and `release.py archive` both pass after
all four actual stage results were retrieved (actual chunks f7c982 and 2f2eba).
The [strict release](acceptance/release-final.json) preserves all 2346 prior
proofs, all 14 configurations and HEAD/index/staged bytes. The archive contains
173 artifacts and 111 canonical source references; root independently verified
every artifact/reference, all 91 live frozen sources and the exact 2358-proof
inventory. [Independent archive review](review/root-acceptance-review.json).
The note/PDF audit is separate. No staging, commit or push was performed.


## Separate note/PDF acceptance

The [document audit](note-final/audit.json) passes: build 27.778890s and
inspection02 1.851864s, with successful actual receipts 6ae29c and 15eaf7.
The inspection retry reused the unchanged PDF/build and a warm Swift cache.
All 35 pages render; 271 badges (64 Rocq/207 Agda), all 283 local targets
among 303 links and the complete three-page MM0 appendix are checked.
Pages 1 and 29–35 were visually reviewed; root independently viewed all
changed pages 30–32. Twenty remote URLs were inventoried without fetching.
All 2358 proofs, 34 protected inputs and Git bytes were preserved.

Inspection01 failed after 34.745352s (exit -5): existing line-break normalization
turned the visibly correct `Rank-`/`four` into `Rankfour`. The sole expected
full-sentence literal was corrected; its complete claim and all other tests
remain checked. No TeX/PDF/build artifact or inspector code changed. The exact
baseline amendment, full failed evidence and normalization diagnosis are
retained. Its original tool completion was context-truncated, so its chunk and
retrieval instant are unavailable; the saved failure result and later failed
status lookup are recorded honestly. This limitation is not attributed to the
successful build or inspection02, whose actual receipts are present.

Document finalization/archive pass as actual df0e6a/1409e5. Root verified all
85 artifacts, three canonical references and all 43 references/nine copied
records for the failed inspection. [Independent note archive review](review/root-note-archive-review.json).
