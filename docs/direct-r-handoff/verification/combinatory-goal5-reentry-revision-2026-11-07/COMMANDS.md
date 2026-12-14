# Low-observation revision: verification record

7 November 2026. Fresh dependency-closure acceptance passes. All checker sessions
are complete and their actual results have been retrieved.
[Mathematical scope and remaining stages](REVISED-INTERFACE.md).
The earlier same-classifier obstruction is unchanged. These three additive
modules repair the output interface and supply an external type-sensitive
weak-head separation criterion; they do not prove iteration, termination,
original-PTS internal soundness or goal5.

## Frozen scope and environment

There are 96 exhaustively enumerated public declarations: 30 in
LowValidityObservations, 24 in WeakHeadBottomSeparation and 42 in
ResourceAnalysisObservations. Actual import discovery gives 55 sources,
including 52 unchanged baseline dependencies. The original namespace roots
are retained (PTSrk12, Interpretation_of_R5, SelfConsistency38). No proof
namespace is replaced with a checker judgment. Dune gains exactly three
modules and a cumulative audit alias.

Rocq9.2.0, OCaml4.14.2, Dune3.23.1, Equations1.3.2+9.2, Stdlib9.1.0; the
pinned environment and baseline are in [SETUP.md](SETUP.md). All 2323 prior
proof sources, original core/ZFC and HEAD/index/staged state are protected.
No staging, commit or push is authorized or performed. The existing dirty
worktree is preserved. This gate covers the actual dependency closure, not
full repository CI.

The reviewed runner is [sealed](runner/runner-hashes.json). Actual dependency
discovery, two independent public inventories, Dune registration, source
origins and the canonical source versions are included. Root independently
checked all 61 snapshot hashes and zero compiled objects before authorizing
fresh compilation. The source-only manifest is
`ba3d46c1b0d407d330d4601ee91073b5068841c1e26299ccae74e4009482043b`;
runner manifest is
`98abafddef0e4ab5b601e7f3a7ede1d4da10552ebe7d1b07ee8ce9df17170548`.

## Focused checks and retained failures

These used the unchanged incremental driver with audited dependency caches;
they are feedback, not fresh acceptance. Exact argv, source hashes, outputs,
timeouts and actual retrieval confirmations are in the
[ten-attempt inventory](worker-feedback/attempts.json) and
[verified artifact map](worker-feedback/artifact-map.json). Source and script
versions are deduplicated. All 10 checks have completed and their actual tool
results have been retrieved.

| Worker / attempt | Exit | Seconds | Result |
| --- | ---: | ---: | --- |
| observations01 | 0 | 0.638 | Initial Boolean observation interface |
| observations02 | 0 | 0.389 | Final literal false-source interface |
| weak-head01 | 1 | 0.239 | Missing explicit nat binder annotation |
| weak-head02 | 0 | 0.316 | Final weak-head criterion |
| observations-graph01 | 1 | 0.411 | Missing bool binder annotations |
| observations-graph02 | 0 | 48.676 | Native generic construction passes |
| observations-graph03 | 124 | 60.090 | Literal-interface reflexivity expands closed trace payload |
| observations-graph04 | 1 | 52.323 | Explicit Pi/arrow template mismatch |
| observations-graph05 | 1 | 52.124 | Unknown Boolean prevents symbolic plug reduction |
| observations-graph06 | 0 | 56.728 | Final closed literal interfaces pass |

The final equality proofs use symbolic evaluation/plug congruence, retaining
the actual closed graph families and trace. They do not change a theorem or
omit a native typing check to bypass the timeout. The sixth actual completion
was returned in a tool result truncated at a context boundary; a subsequent
poll reported the completed session absent, and the retained completed result
and output were re-read. The receipt records this distinction without inventing
a retrieval timestamp.

The final focused commands were:

```sh
python3 _build/resource-reentry-revision-20261107/feedback/check.py observations 02 LowValidityObservations --seconds 60
python3 _build/resource-reentry-revision-20261107/feedback/check.py weak-head 02 WeakHeadBottomSeparation --seconds 60
python3 _build/resource-reentry-revision-20261107/feedback/check.py observations-graph 06 ResourceAnalysisObservations --seconds 60 --cache _build/resource-reentry-revision-20261107/observations/build/default
```

The independent runner review found one timeout-evidence issue in dependency
discovery. It was fixed before sealing: launch metadata is persisted first;
timeout/launch-failure diagnostics are archived before failing. A mock timeout
check confirms retention. A draft Dune-plan check also failed on a surplus
leading blank line; the failed plan and exact correction are retained. The
final check requires the exact authorized insertion and keeps every baseline
line. Neither change weakens proof acceptance.

## Fresh acceptance

[Final acceptance](acceptance/final.json) passes. All 96 explicit public
declarations are closed (169 total reports). All 55 source versions and56
compiled objects match, and objects are unchanged after kernel checking.
The complete [assumption inventory](acceptance/inventory.txt) is byte-identical
to [fresh pristine](acceptance/pristine-inventory.txt): upstream dependent
functional extensionality only, no new axiom, unsafe fixpoint, type-in-type or
assumed positivity. All 2323 prior proofs, original core/ZFC, actual dependencies,
Dune registration and HEAD/index/staged state are preserved; outside delta 0.

| Stage | Exit | Seconds | Actual completion retrieved |
| --- | ---: | ---: | --- |
| Fresh source build | 0 | 470.545379 | Yes |
| Complete recursive VM kernel | 0 | 524.660994 | Yes |
| Fresh pristine build | 0 | 3.082562 | Yes |
| Fresh pristine kernel | 0 | 6.429896 | Yes |

Exact argv, launch/completion and separate retrieval timestamps are in
[final.json](acceptance/final.json), the per-stage command/result/retrieved
files and [tool observations](acceptance/tool-observations.json). The sealed
runner used 4800s fresh/kernel budgets, 600s pristine budgets and jobs 2. No
fresh stage failed or was retried; no checker remains active.

```sh
python3 _build/resource-reentry-revision-20261107/audit-runner/authorize.py --freeze-confirmed
python3 _build/resource-reentry-revision-20261107/audit-runner/run.py fresh
python3 _build/resource-reentry-revision-20261107/audit-runner/run.py pristine-build
python3 _build/resource-reentry-revision-20261107/audit-runner/run.py pristine-kernel
python3 _build/resource-reentry-revision-20261107/audit-runner/run.py kernel
python3 _build/resource-reentry-revision-20261107/audit-runner/final.py
python3 _build/resource-reentry-revision-20261107/audit-runner/archive.py
```

The two build branches were independent; each kernel started only after its
build completion was actually retrieved. The [acceptance manifest](acceptance/manifest.json)
verifies 187 artifacts and75 [canonical source references](acceptance/source-map.json).
Focused feedback separately verifies338 artifacts/10 attempts. Earlier setup
and draft records retain their historical pending status; they are superseded
by the completed acceptance, not rewritten as if they had already passed.

## Research note and PDF

[Document audit](note-final/audit.json) passes independently: one build
27.922297s, one inspection36.361926s, both exit 0 and actually retrieved.
The34-page PDF has271 proof badges (64 Rocq/207 Agda), all 283 local targets among
303links and a complete three-page MM0 appendix. Twenty remote URLs were
recorded without reachability claims. Only pages 29–31 changed; all were
visually reviewed, together with 1,27–28,32–34. No layout repair was needed.
All 2326 proof sources and 34 document/configuration inputs remained unchanged.

The preserved counterexample is followed by the exact Obs0/U12/U13 interface,
the U2/Can2 iteration gap and the external typed-probe criterion. A staging-only
metadata label was corrected after initial document finalization; its initial
report and correction remain archived. No source/PDF edit or rebuild resulted.
TeX SHA256:
`825450122c6b6e18212fe4fbad5498bdabc74e321ac91a5396869e692bed6673`;
PDF SHA256:
`2630b45246572197ad99f3cd8434ba323e58815e7a021aeff957799833507fe4`.

## Final document and preservation check

The [final document check](review/final-document-check.json) passes 921 local
path links, with no missing paths or trailing-whitespace errors. It independently
revalidates all 187 acceptance artifacts, 75 canonical source references, 55
frozen live sources, the exact Dune registration and current TeX/PDF hashes.
Scoped Git diff checks pass. Anchor semantics and external reachability are
outside this path-link check. No new proof build is performed by it.
