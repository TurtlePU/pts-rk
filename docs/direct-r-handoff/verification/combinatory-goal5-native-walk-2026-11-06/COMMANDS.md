# Native substitution traversal: commands and evidence

This gate checks the seven-module native relation, its constructors, both Analysis endpoint maps, and the unchanged-U1 residual validity map. It does not establish standard coverage, uniform native assembly from arbitrary compatible source Analysis, exact output computation, context splice, arbitrary scope/reentry, original typing adequacy, or internal consistency. See [MERGED-PLAN.md](MERGED-PLAN.md) for the remaining construction.

## Focused feedback

The focused loop used the pinned `tools/check-rocq-dev.sh` interface and dependency caches, with `rocq c -time`. The frozen wrapper is recorded once by hash in [worker-feedback/version-map.json](worker-feedback/version-map.json); its SHA-256 is `6e5bf2587f0142344c7443d25c5dc55de1eced04cc3b141b567d5a64b16b507c`. Each attempt retains the exact driver and compiler argv, environment, timeout, source hash, start/completion times, exit, and log. [attempts.json](worker-feedback/attempts.json) indexes all 36 attempts: 32 compiler runs (8 successful versions, 20 errors, 4 timeouts), one preparation failure before compilation, and three prepare-only trials. Failures and superseded source versions are retained.

The final candidate feedback was:

| Module (ResourceSubstitution prefix) | Final attempt | Seconds | Exit | Closed reports |
| --- | --- | ---: | ---: | ---: |
| Walk | [walk/06](worker-feedback/walk/checks/06/result.json) | 43.415095 | 0 | 2 |
| WalkConstructorCore | [constructorcore/01](worker-feedback/constructorcore/checks/01/result.json) | 207.158936 | 0 | 2 |
| WalkConstructors | [constructors/03](worker-feedback/constructors/checks/03/result.json) | 22.705215 | 0 | 2 |
| WalkEndpointCore | [endpoint-core/04](worker-feedback/endpoint-core/checks/04/result.json) | 278.521584 | 0 | 2 |
| WalkEndpoints | [endpoints-final/12](worker-feedback/endpoints-final/checks/12/result.json) | 7.059914 | 0 | 2 |
| WalkResidual | [validity/residual04](worker-feedback/validity/checks/residual04/result.json) | 1.171775 | 0 | 5 |
| WalkValidity | [validity/fold02](worker-feedback/validity/checks/fold02/result.json) | 67.667422 | 0 | 3 |

The seven final runs total 627.699349 seconds. These warm focused checks are feedback, not fresh acceptance. Helper `retrieved_at` fields describe the helper's postcheck observation; worker `tool-retrievals.json` files separately confirm actual tool-result observations, without inventing earlier timestamps.

[worker-feedback/manifest.json](worker-feedback/manifest.json) verifies 1072 archived artifacts. Source/script/configuration versions are deduplicated by hash; exact previously archived sources are referenced instead of copied. No compiled objects are archived. [version-map.json](worker-feedback/version-map.json) and [artifact-map.json](worker-feedback/artifact-map.json) reconstruct the original evidence layout.

## Sealed fresh audit

All seven sources passed focused checks and were frozen before root registered them and the focused/cumulative audit aliases in Dune. The independently reviewed source closure has exactly 83 files: seven candidates and 76 byte-identical task-baseline dependencies. The public audit covers 203 declarations, including all seven explicit constructor names. Both the production parser and an independent comment/string-aware sentence parser produced the same inventory. The runner rejects unapproved changed dependency bytes, not merely unapproved paths. The two exact insertion-only Dune edits, original library names, proof-free alias reproduction, core/ZFC protection, HEAD, raw index, and staged state are checked again during every stage.

The sealed [runner](runner/) records all policies, source origins, discovery, manifests, and exact commands. The following were executed from the repository root on 2026-11-06; each returned exit 0 before stages launched:

```sh
python3 _build/resource-native-walk-20261106/audit-runner/seal.py --root-final-list-confirmed
python3 _build/resource-native-walk-20261106/audit-runner/prepare.py
python3 _build/resource-native-walk-20261106/audit-runner/authorize.py --freeze-confirmed
```

Preparation at 12:27:01 UTC created a source-only snapshot and a fresh absolute Dune build directory, with no copied objects. The accepted baseline inventory contains 2311 observed proofs. The pristine comparison revision is `723cf2ec61c737ae82ba33d2e7db44f650122b0e`. No source, runner, or Dune edit is permitted after sealing.

Stage commands (the fresh and pristine builds run independently; each kernel stage follows its retrieved successful build):

```sh
python3 _build/resource-native-walk-20261106/audit-runner/run.py fresh
python3 _build/resource-native-walk-20261106/audit-runner/run.py pristine-build
python3 _build/resource-native-walk-20261106/audit-runner/retrieve.py pristine-build
python3 _build/resource-native-walk-20261106/audit-runner/run.py pristine-kernel
python3 _build/resource-native-walk-20261106/audit-runner/retrieve.py pristine-kernel
python3 _build/resource-native-walk-20261106/audit-runner/retrieve.py fresh
python3 _build/resource-native-walk-20261106/audit-runner/run.py kernel
```

Fresh build uses `opam exec -- timeout 2400 dune build --root <source-only-snapshot> --build-dir <fresh-absolute-build-dir> --display=short --no-buffer -j 2 resource_native_walk_audit/ResourceNativeWalkAudit.vo`. Pristine build uses the same pinned environment, a separate Git-source snapshot, `timeout 600`, `-j 2`, and target `theories/Ranks.vo`. Recursive kernel checking uses `rocq check -o -bytecode-compiler yes` with the original library names; no module is excluded from recursive checking. Every stage records command start, process completion, and subsequent tool retrieval separately. Exact absolute argv are preserved in stage JSON files.

Toolchain: Rocq 9.2, OCaml 4.14.2, Dune 3.23.1, Equations 1.3.2+9.2, Stdlib 9.1.0. Full package versions are retained in `versions.log`.

Fresh build passed in 1098.541530 seconds, compiling all 83 source modules and the generated 203-declaration audit. Pristine build passed in 3.021562 seconds and pristine recursive kernel checking passed in 6.470801 seconds; all three results have been retrieved. The first full recursive kernel check reached `WalkConstructorCore.open_type_sorted` after finishing `WalkEndpoints`, then hit its 2400-second limit: exit 124 after 2400.168816 seconds, with preservation checks passing and the result retrieved. This is a retained timeout, not a successful full kernel audit. All 84 compiled objects remain byte-identical to their precheck hashes. The constructor core, constructors and audit wrapper were not completed by that attempt.

Root reviewed a separately sealed [kernel continuation runner](kernel-continuation-runner/README.md), changing only the command timeout from 2400 to 4800 seconds and retaining the exact complete recursive VM audit target, arguments, 84 objects, source/runner seals and prior evidence. The original failed log/result/receipt are pinned and unchanged. No fresh compilation or proof modification was performed. The complete check is repeated from the beginning; it does not skip completed dependencies. [final-review.diff](kernel-continuation-runner/final-review.diff) records the full acceptance-rule delta: use the explicitly authorized successful supplemental stage, retain the original timeout, and preserve every source, declaration, assumption, Git/Dune and pristine equality check.

```sh
python3 _build/resource-native-walk-20261106/kernel-continuation/prepare.py
python3 _build/resource-native-walk-20261106/kernel-continuation/seal.py --root-review-confirmed
python3 _build/resource-native-walk-20261106/kernel-continuation/run.py
```

The supplemental full recursive VM kernel check passed in 2487.527862 seconds, exit 0, with every compiled object unchanged. Its process completed at 14:11:16.388712 UTC; actual tool-result observation and the later receipt are recorded separately. No theorem or preservation error occurred in either kernel attempt. Final acceptance passed at 14:12:15.957666 UTC, and the archive verified successfully.

```sh
python3 _build/resource-native-walk-20261106/kernel-continuation/retrieve.py
python3 _build/resource-native-walk-20261106/kernel-continuation/final.py
python3 _build/resource-native-walk-20261106/kernel-continuation/archive.py
```

| Audit stage | Seconds | Exit | Result |
| --- | ---: | ---: | --- |
| Fresh source-only compilation and public audit | 1098.541530 | 0 | [fresh.result.json](acceptance/fresh.result.json) |
| Original full recursive kernel attempt | 2400.168816 | 124 | [retained timeout](acceptance/kernel.result.json) |
| Supplemental full recursive VM kernel | 2487.527862 | 0 | [kernel-continuation.result.json](acceptance/kernel-continuation.result.json) |
| Fresh pristine build | 3.021562 | 0 | [pristine-build.result.json](acceptance/pristine-build.result.json) |
| Fresh pristine recursive kernel | 6.470801 | 0 | [pristine-kernel.result.json](acceptance/pristine-kernel.result.json) |

[final.json](acceptance/final.json) confirms exactly 83 compiled/frozen/live source files, 203 distinct public declarations each reported closed, 340 closed reports in total, the complete recursive VM kernel check, and byte-for-byte equality with the fresh pristine transitive inventory. The baseline records 2311 observed proof files; no additional outside proof changes were observed. Exact Dune registration, original library names, immutable original core/ZFC, HEAD, raw index and staged state all passed. There are 12 pristine compiled sources. [manifest.json](acceptance/manifest.json) verifies 120 acceptance artifacts; [source-map.json](acceptance/source-map.json) verifies canonical source references, and both sealed runners are referenced explicitly. No compiled objects are archived. `kernel.result.json` remains exit 124; the successful kernel stage is explicitly `kernel-continuation`.

The full logs also show repeated checking of nested exported module aliases. This is a possible future performance refactor; no proof or alias changes were made during this acceptance. The acceptance manifest covers the acceptance evidence only, while worker-feedback and both runners have their own manifests. Root handoff documents, this command summary, MERGED-PLAN and note-final are outside its scope. No whole-repository CI, Agda or MM0 rebuild, commit, stage, or push is claimed by this gate.
