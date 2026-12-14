# Fixed native duplication — verification

Fresh focused acceptance PASS: 473 explicit declarations, all closed; 680 total closed reports; 104 compiled/frozen/live source matches.
Build 2483s, full recursive VM kernel 3893s, pristine build 3s/kernel 7s: all exit0 and retrieved.
Complete assumptions equal pristine723cf2e: inherited dependent functional extensionality only, no new axioms or unsafe entries. All 836 other Rocq sources and all 1712 pre-turn proof sources (including Agda), HEAD/index/staged diff are unchanged. No staging, commit or push.
[Final audit](acceptance/final.json). The exact frozen source/Dune manifest is
[final-freeze18.json](final-freeze18.json). All subprocesses were retrieved;
no checker remains active.

## Focused proof checks

Each archive contains commands, retrieved exit/timing records, deduplicated
source versions, accepted source/bytecode hashes and dependency source hashes.
Failures and timeouts are retained. Cached dependency success is feedback only.

| Layer | Accepted feedback | Evidence |
| --- | --- | --- |
| Context append laws | 7.114s, four closed reports | [context-laws](context-laws/RESULT.md) |
| Literal residual, type decomposition, inverse helper, final reverse | 1.489 / 120.361 / 72.718 / 105.766s | [root-feedback](root-feedback/RESULT.md) |
| Raw native assembly and standard realization | 134.888 / 59.313s | [worker-assembly](worker-assembly/RESULT.md) |
| Derived guards and forward validity | type103.243s / term95.424s | [forward](forward/RESULT.md) |
| Diagonal core, generation, truth, Trace, Holds | 51.289 / 89.994 / 179.533 / 284.746 / 18.628s | [diagonal](diagonal/RESULT.md) |
| Diagonal constructors and all-raw realization | 318.121 / 18.142s | [worker-diagonal](worker-diagonal/RESULT.md) |
| Final diagonal graph/guard/forward adapter | type175.557s / term180.335s | [diagonal-frame](diagonal-frame/RESULT.md) |

Default feedback limit remains180s. After profiled successful calculations
and measured replay overruns, unchanged Trace, constructor and final-adapter
candidates received separately recorded360s checks. These did not omit replay
or alter mathematical premises. New modules avoid exported nested Module aliases.

The live Dune driver also passed the residual module in72s:

```sh
PTSRK_DEV_BUILD_DIR=/tmp/pts-rk-native-duplication-20261030/dune-feedback \
PTSRK_DEV_LOG_DIR=/tmp/pts-rk-native-duplication-20261030/live-dune \
DIRECT_R_STAGE_SECONDS=180 \
bash tools/check-rocq-dev.sh theories/self_consistency/ResourceDuplicateResidual.vo
```

The previous unrelated duplicate-project obstacle did not recur. Isolated
feedback snapshots keep dependency versions exact and parallel workers separate.

## Fresh acceptance

Runner: `/tmp/pts-rk-native-duplication-acceptance-20261030/AUDIT.sh`.
The reviewed scripts are frozen with the evidence. Preparation requires the
root-confirmed source freeze and an exhaustive new-module inventory against the
turn baseline; it creates fresh source-only and pristine upstream snapshots.

```sh
bash /tmp/pts-rk-native-duplication-acceptance-20261030/AUDIT.sh prepare --freeze-confirmed
bash /tmp/pts-rk-native-duplication-acceptance-20261030/AUDIT.sh build
bash /tmp/pts-rk-native-duplication-acceptance-20261030/AUDIT.sh kernel
bash /tmp/pts-rk-native-duplication-acceptance-20261030/AUDIT.sh pristine
bash /tmp/pts-rk-native-duplication-acceptance-20261030/AUDIT.sh final
```

Every subprocess must be retrieved before final acceptance. The suite explicitly
checks473 declarations, including10 constructors; automatically generated schemes
are included in recursive kernel checking. Build and full recursive VM kernel
budgets are7200s, reflecting the preceding closure's1648s/3294s plus these new
proofs. No recursive dependencies, source coverage or assumption comparison are
skipped. The complete inventory must equal pristine723cf2ec61c737ae82ba33d2e7db44f650122b0e.
Every compiled source must match its frozen/live bytes, and all1712 pre-turn
proofs, HEAD, index entries and staged diff must remain unchanged.

## Note and scope

The [note audit](note/audit.json) passes: build28.949s,32 pages rendered,
64Rocq/207Agda proof badges,303links, clean required TeX diagnostics. Pages27–28
were visually inspected. No unchanged Agda/MM0 rebuild or full-repository CI
is claimed. Exact scripts, inspection text/links and affected-page images are
retained under [note](note/).

The fixed native gate constructs both graphs and both low-validity maps from
independent same-u children and operational evidence. Standard raw endpoint
coverage and standard diagonal coverage have separate checked interfaces;
[the contract review](worker-diagonal/FINAL-CONTRACT-REVIEW.md) records their
beta comparison and the absence of a named final standard-spine theorem.
Arbitrary native graph inversion, general annotated resource substitution,
original-PTS resource adequacy, native failure outcomes and internal consistency
remain open. [Next structural substitution contract](NEXT-RESOURCE-SUBSTITUTION.md).

[Original-PTS adequacy boundary](RESOURCE-ADEQUACY-BOUNDARY.md) records a read-only source audit, not an additional compiled theorem or a change to the frozen candidate.

[Concrete next driver](worker-diagonal/NEXT-THREE-OCCURRENCE-DRIVER.md) refines that plan without changing the frozen proof candidate.
