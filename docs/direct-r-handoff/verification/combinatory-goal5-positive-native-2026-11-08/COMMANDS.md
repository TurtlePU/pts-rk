# Native positive-checking and beta-return: commands and evidence

**Accepted:** all **137 requested public reports are closed**, among **220 total closed reports**. Fresh source-only compilation covers the exact **50-source closure and 51 objects**. Complete recursive VM checking passes, and the full assumption inventory equals freshly built and checked pristine `723cf2ec61c737ae82ba33d2e7db44f650122b0e`: inherited dependent functional extensionality only, no type-in-type, unsafe fixpoints or assumed positivity. This is dependency-closure acceptance, not full repository CI.

[Final result](acceptance/final.json), [public reports](acceptance/public-reports.json), [complete inventory](acceptance/inventory.txt), and [strict preservation release](acceptance/release-final.json) provide the machine evidence. [Source review](SOURCE-REVIEW.md) and [construction](CONSTRUCTION.md) state the mathematical scope.

| Final additive module | Explicit declarations |
| --- | ---: |
| [PositiveNormalizationPartialSoundness](../../../../theories/self_consistency/PositiveNormalizationPartialSoundness.v) | 11 |
| [PositiveNormalizationTraceAgreement](../../../../theories/self_consistency/PositiveNormalizationTraceAgreement.v) | 27 |
| [PositiveNormalizationFrameCode](../../../../theories/self_consistency/PositiveNormalizationFrameCode.v) | 15 |
| [PositiveNormalizationNativeTrace](../../../../theories/self_consistency/PositiveNormalizationNativeTrace.v) | 49 |
| [PositiveNormalizationNativeValidity](../../../../theories/self_consistency/PositiveNormalizationNativeValidity.v) | 14 |
| [PositiveNormalizationNativeFrame](../../../../theories/self_consistency/PositiveNormalizationNativeFrame.v) | 21 |

The concrete result is partial-worker safety, external exact checker/trace agreement, the literal three-input return program, native trace constructors, derived Boolean guards, and checking/low-validity preservation for the lambda-return continuation. Native trace fibres are U16 with U4 motives; leaf constructor types have rank 16, recursive constructors/guards/frame types rank 17, the code-building program type rank 4, and Holds rank 1. The output-tree equation is local to this return operation; it does not bound the preceding computation.

The final output trace and truth are constructed from independent substitution evidence and recursive child state. General native trace availability, recursive substitution/source admission, quantitative resource sufficiency, full malformed/failing-input coverage and internal consistency remain open. Generated declarations are covered by the complete recursive kernel audit; the 137 count is the independently inventoried explicit API.

## Fresh stages

Pinned versions: Rocq core/runtime 9.2.0 (banner 9.2), OCaml 4.14.2, Dune 3.23.1, Equations 1.3.2+9.2 and Stdlib 9.1.0. [Exact outputs](acceptance/versions.log). The absolute fresh build uses two jobs, a 2400s fresh limit, 4800s complete recursive VM limit and 600s pristine limits. Both prepared snapshots contained zero compiled objects.

```sh
python3 _build/positive-native-20261108/audit-runner/discover.py --reviewed-candidate-list
python3 _build/positive-native-20261108/audit-runner/seal.py --root-final-list-confirmed
python3 _build/positive-native-20261108/audit-runner/prepare.py
python3 _build/positive-native-20261108/audit-runner/authorize.py --freeze-confirmed
python3 _build/positive-native-20261108/audit-runner/run.py fresh
python3 _build/positive-native-20261108/audit-runner/run.py pristine-build
python3 _build/positive-native-20261108/audit-runner/retrieve.py pristine-build
python3 _build/positive-native-20261108/audit-runner/run.py pristine-kernel
python3 _build/positive-native-20261108/audit-runner/retrieve.py pristine-kernel
python3 _build/positive-native-20261108/audit-runner/retrieve.py fresh
python3 _build/positive-native-20261108/audit-runner/run.py kernel
python3 _build/positive-native-20261108/audit-runner/retrieve.py kernel
python3 _build/positive-native-20261108/release.py finalize
python3 _build/positive-native-20261108/release.py archive
```

Fresh and pristine builds launched independently. Each actual completed build result was retrieved before its kernel stage. Exact executable arguments are retained in each linked command record; these sealed run directories are immutable evidence.

| Stage | Seconds | Exit | Session | Actual retrieval chunk |
| --- | ---: | ---: | ---: | --- |
| [fresh](acceptance/fresh.command.json) | 627.418064 | 0 | 22672 | `921306` |
| [kernel](acceptance/kernel.command.json) | 377.207986 | 0 | 62325 | `271980` |
| [pristine-build](acceptance/pristine-build.command.json) | 3.066563 | 0 | 79078 | `6440b4` |
| [pristine-kernel](acceptance/pristine-kernel.command.json) | 6.515148 | 0 | 56800 | `479cf5` |

All four [actual tool receipts](acceptance/actual-tool-retrievals.json) are complete. Process completion, poststage protection checks and result retrieval are recorded separately. Objects remained byte-exact through full recursive checking. No checker remains active.

## Focused attempts

All **12 attempts** are retained: **7 passes, 2 errors, 3 timeouts**. [Attempt inventory](worker-feedback/attempts.json), [retrieval inventory](worker-feedback/tool-retrieval-inventory.json) and [383-artifact manifest](worker-feedback/manifest.json). Source/script/config versions are deduplicated; failures and timeout results were not replaced by later passes.

| Worker | Attempt | Exit | Seconds |
| --- | --- | ---: | ---: |
| partial-soundness | [01](worker-feedback/partial-soundness/checks/01/result.json) | 0 | 0.373527 |
| trace-agreement | [01](worker-feedback/trace-agreement/checks/01/result.json) | 0 | 0.370617 |
| positive-frame-code | [01](worker-feedback/positive-frame-code/checks/01/result.json) | 1 | 0.298552 |
| positive-frame-code | [02](worker-feedback/positive-frame-code/checks/02/result.json) | 124 | 60.062165 |
| positive-frame-code | [03](worker-feedback/positive-frame-code/checks/03/result.json) | 0 | 1.275178 |
| native-trace | [01](worker-feedback/native-trace/checks/01/result.json) | 124 | 60.080368 |
| native-trace | [02](worker-feedback/native-trace/checks/02/result.json) | 124 | 180.080680 |
| native-trace | [03](worker-feedback/native-trace/checks/03/result.json) | 0 | 197.952874 |
| native-validity | [01](worker-feedback/native-validity/checks/01/result.json) | 0 | 30.804824 |
| native-frame | [01](worker-feedback/native-frame/checks/01/result.json) | 1 | 0.261650 |
| native-frame | [02](worker-feedback/native-frame/checks/02/result.json) | 0 | 145.310994 |
| warm-branching-operations | [01](worker-feedback/warm-branching-operations/checks/01/result.json) | 0 | 6.904854 |

NativeTrace attempts 01/02 timed out at 60/180s while closing reflected proofs. Attempt 03 checked the exact same source successfully in 197.952874s under the approved longer bound. FrameCode retains its earlier elaboration failure and 60s timeout before its symbolic quotation proof passed. NativeFrame retains the missing direct import failure before the final 145.310994s pass. The unchanged BranchingCarrierOperations warm check was preparatory; that module is not imported by the final 50-source closure.

**Focused provenance limitation:** PartialSoundness 01 lost its original launch/session handle when tool output was compacted. Its [receipt](worker-feedback/partial-soundness/tool-retrievals.json) records later actual retrieval of the persisted result, status and full compiler log; it does not invent an original-session identifier or retrieval time. The original receipt is retained separately. The four independent fresh acceptance sessions above have complete actual completion receipts.

The bounded development interface was:

```sh
python3 _build/positive-native-20261108/feedback/check.py WORKER NEW_LABEL MODULE --seconds 60
```

Successful peer caches were passed explicitly with `--cache`; every seeded object was authenticated against an accepted audit or successful exact-source peer result. This helper pins the pre-registration baseline, so a new continuation needs a new protected task baseline before further focused checks. Cached feedback does not supply fresh assumption or kernel evidence.

## Preservation and archive

Strict release preserves every one of the **2,340 prior proof files**, original core/ZFC bytes, configuration and HEAD/index/staged state. Only six additive modules and the exact reviewed Dune insertions are accepted; current proof count is 2,346. Outside proof delta is 0. No staging, commit or push was performed. The note/PDF [document audit](note-final/audit.json) is separate; no PDF rebuild was performed for this command summary.

The [acceptance manifest](acceptance/manifest.json) authenticates **190 artifacts**; the [source map](acceptance/source-map.json) checks **70 canonical references**. Existing accepted source versions are referenced rather than copied wholesale.

| Identity | SHA-256 |
| --- | --- |
| Acceptance manifest | `e756b21a4fd9c5afd6536b56292bd7c7e928355336fa49423de17d53e30977b1` |
| Final result | `24596967d42c850d8de027cc45536fb1470a836b204151e8a8ccce48e85c2985` |
| Feedback manifest | `d259b62f9caecbea9c98f03f3be54baab0029b68d9c96aed52aee1fd00293049` |
| Source-only snapshot | `7ef780a14adabf277c5ff041b5f5dd1e522b1ac4aea20eb704c38cc86992a4b4` |
| Sealed runner | `e553622804f6a2d726c2b41184b7345e1e6d448f060bf07df378811e70cbddd8` |
| Public coverage | `ab84357784e80cf6f4b418cd9d3ed42c4aa02e450693bf7bb5d41868545db77a` |

[Remaining work](NEXT.md) starts with reusable native worker transitions/iteration and trace availability with explicit resources. This accepted component does not complete the bounded native interface or goal 5.
