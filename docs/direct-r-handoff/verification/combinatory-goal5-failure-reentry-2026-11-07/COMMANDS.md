# Raw execution and persistent failure: verification

7 November 2026. All three candidates pass fresh acceptance. The [theorem scope and remaining work](FAILURE-PROTOCOL.md)
distinguish external raw-worker totality, native accumulated failure and
selected-operation realization from uniform native execution/internal soundness.

## Frozen inputs and environment

Three new modules are registered by exact insertion-only Dune changes:
ResourceFailureState, ResourceSubstitutionFailureCoverage and
ResourceFailureSelected. Independent public inventories agree on 95 declarations
(51/13/31). Actual import discovery gives 112 sources: 109 preserved baseline
dependencies plus the three additions. All 2326 previous proof files, 103
original core/ZFC files and 14 configuration files are protected, together
with the original HEAD/index/staged state. There is no commit or push.

Pinned environment: Rocq 9.2.0, OCaml 4.14.2, Dune 3.23.1, Equations 1.3.2+9.2,
Stdlib 9.1.0. [Setup and baseline](SETUP.md) records exact versions, commands,
cache provenance and preservation. The incremental cache union has 143
source/object pairs matching accepted inventories; it is used only for
focused feedback. No warm object enters fresh acceptance.

The [sealed runner](runner/runner-hashes.json) keeps source-only compilation,
exhaustive public reports, COMPLETE recursive VM checking, fresh pristine
comparison and exact source/object/registration checks. Its script changes
from the earlier reviewed runner are task path/name changes only. Root
independently verified all 119 source-snapshot hashes and zero compiled objects
before authorizing fresh checks. Snapshot manifest:
`403741c37a2d94f7167582aef17c48df9d30fc2cb6e25743d013e1751d9f28aa`;
runner manifest:
`c573a27f6b1abd522ced12807727be6757c963b266e572432c5453e683147749`.
Live Dune:
`c79397136a011c787a312e42b17ab183707f8b5451d414d1b423dd626dd44204`.

## Focused checks and failures

All 24 attempt results are retained, with separate actual tool retrievals,
source/script versions and dependency provenance in the
[attempt inventory](worker-feedback/attempts.json) and
[artifact map](worker-feedback/artifact-map.json). The 736-artifact feedback
archive is separate from fresh proof acceptance. The three warm passes rebuild
UNCHANGED regression dependencies whose old objects were not authenticated by
the selected cache inventories. Two preparation failures launched no compiler.

| Worker / label | Exit | Seconds | Compiler launched |
| --- | ---: | ---: | --- |
| warm-beta/01 | 0 | 0.418068 | Yes |
| warm-order/01 | 1 | — | No |
| warm-order/02 | 0 | 0.258360 | Yes |
| warm-failure/01 | 0 | 0.250196 | Yes |
| failure-state/01 | 1 | 0.745565 | Yes |
| failure-state/02 | 1 | 0.558627 | Yes |
| failure-state/03 | 0 | 0.593183 | Yes |
| failure-state/04 | 1 | 0.575389 | Yes |
| failure-state/05 | 0 | 1.127730 | Yes |
| failure-coverage/01 | 1 | — | No |
| failure-coverage/02 | 1 | 0.263386 | Yes |
| failure-coverage/03 | 1 | 0.350956 | Yes |
| failure-coverage/04 | 1 | 0.404749 | Yes |
| failure-coverage/05 | 1 | 0.366393 | Yes |
| failure-coverage/06 | 1 | 0.331041 | Yes |
| failure-coverage/07 | 1 | 0.313323 | Yes |
| failure-coverage/08 | 1 | 0.315513 | Yes |
| failure-coverage/09 | 1 | 0.301811 | Yes |
| failure-coverage/10 | 0 | 0.869254 | Yes |
| selected/01 | 1 | 9.498855 | Yes |
| selected/02 | 124 | 60.086518 | Yes |
| selected/03 | 0 | 7.642456 | Yes |
| selected/04 | 1 | 14.387736 | Yes |
| selected/05 | 0 | 15.216718 | Yes |

The state fixes were ordinary relation-congruence/import and empty-index
elaboration corrections. Coverage fixes concerned imports, mutual-induction
binder order, list-length equations and exact worker simplification. Selected
attempt 02 timed out while expanding the closed observational family during
application evaluation; the existing structural named-application lemma avoids
that expansion. Its theorem and dependency scope remain unchanged. Later
selected checks include the actual-source-Valid mismatch regression.
Every error and the 60-second timeout remain failed records; none is relabelled
as acceptance. The last passes are 1.127730s/0.869254s/15.216718s.

Exact argv are in each retained result. The common focused command is:

```sh
python3 _build/resource-failure-reentry-20261107/feedback/check.py WORKER LABEL MODULE --seconds 60
```

The helper invokes the unchanged `tools/check-rocq-dev.sh`, original namespaces
and Rocq `-time`. Explicit successful peer caches supply newly checked candidate
or unchanged warm dependencies; source/object hashes are checked before reuse.

## Fresh acceptance

[Final acceptance](acceptance/final.json) passes. Every stage exits 0 and its
actual completed tool result is retrieved:

| Stage | Seconds | Process completion UTC | Actual retrieval UTC |
| --- | ---: | --- | --- |
| Fresh source-only build | 1915.690056 | 20:20:17.541 | 20:20:23.891 |
| Complete recursive VM kernel | 2508.915989 | 21:02:13.042 | 21:02:21.198 |
| Pristine build | 3.208631 | 19:48:25.006 | 19:48:33.927 |
| Pristine recursive kernel | 6.383355 | 19:48:40.554 | 19:48:49.072 |

All 95 public declarations are closed (409 total reports). All 112 source
versions and 113 compiled objects match, with objects unchanged after the
kernel check. The complete inventory exactly equals fresh pristine 723cf2e:
inherited dependent functional extensionality only; no new axiom, type-in-type,
unsafe fixpoint or assumed positivity. All 2326 prior proofs, actual dependencies,
core/ZFC, exact registration and HEAD/index/staged state pass preservation;
outside delta 0. No checker remains active for this gate.

Exact commands and separate process/retrieval records are retained for
[fresh](acceptance/fresh.command.json), [kernel](acceptance/kernel.command.json),
[pristine build](acceptance/pristine-build.command.json) and
[pristine kernel](acceptance/pristine-kernel.command.json).
Budgets were 4800s for fresh/kernel and 600s for pristine stages, jobs 2.
The archive verifies 229 artifacts and 133 canonical source references;
root independently rechecked every artifact/reference, all 112 live source
hashes and the complete pristine inventory before authorizing later work.
Manifest SHA256:
`b571c68c8a0d1ff1e674495fda77669c91a0358d0bbb00305612b873cc52f718`.
This is actual dependency-closure acceptance, not full repository CI.

## Note/PDF

[Document acceptance](note-final/audit.json) passes independently. Accepted v2
build 29.760048s/inspection 41.943469s both exit 0 and actual sessions 75847/86681
were retrieved. The 34-page PDF retains 271 badges (64 Rocq/207 Agda), all 283 local
targets among 303 links and the complete three-page MM0 appendix. Twenty remote
URLs were recorded without reachability claims. Actual changed pages 29–31,
plus 1, 27–28, 32–34, were visually reviewed. All 2329 proof sources and 34 pinned
document/configuration inputs remained unchanged.

The new block preserves the old counterexample and distinguishes external raw
operational totality, persistent false status, concrete closed-input selected
execution and still-open uniform native construction. V1 built/inspected but
failed visual review because a bare text macro was rendered literally. Its
source, PDF, logs, original conclusions and actual sessions 39128/19187 are
retained in [failed-note-v1](note-final/failed-note-v1). Wrapping the same approved macro
in math delimiters is the sole v2 correction. A new rendered-sentence assertion
also checks that the macro is not printed literally. No proof/configuration
change or weakening of document checks was involved.

The document archive verifies 92 entries and 7 canonical references.
TeX SHA256:
`630fe66ae51c4afc4d4126454a8750f7d1f97e14db71f87948b4d04fdd0c2163`;
PDF SHA256:
`34ac79c4c388cec3a33c6cdb5feebe5f9b75e1a2d2495c4aea5c1c8724c07484`.

## Separate conditional-observation experiment

The [producer review](PRODUCER-DESIGN.md) led to native Good-family, guard,
conditional-work and conjunction terms. The scratch pass (0.480407s) and exact
final-header pass (0.556649s) are warm feedback, outside this 95-declaration
gate. Their [separate verification record](../combinatory-goal5-conditional-observation-2026-11-07/COMMANDS.md)
retains the initial version-banner setup failure and all source versions.
The normal 27-declaration gate now passes independently: 29 sources/30 objects,
fresh build 58.450s and complete recursive VM 27.207s, both pristine stages
and all 2329 prior-proof preservation checks. Promotion and source-only
preparation occurred only after this gate's accepted archive was independently
verified; that archive remains byte-for-byte unchanged. These terms carry only
low semantic payloads and do not supply native output generation, scope or iteration.

## Joint final document and archive check

The [independent review script](review/final-document-check.py) checks current
local documentation links, all four added proof files, both accepted archives
and their canonical references, all 2330 current proof hashes, the sequential
registration changes and the accepted TeX/PDF audit. It invokes no compiler.
Its result is recorded at `review/final-document-check.json`; historical
stage receipts and accepted artifact manifests remain immutable.
