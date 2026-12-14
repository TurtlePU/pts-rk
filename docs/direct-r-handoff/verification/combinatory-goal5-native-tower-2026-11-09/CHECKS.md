# Native tower verification — 9 November 2026

[Fresh acceptance](acceptance/final.json) passes for four new modules plus the
unchanged external tower-domain specification: **88 explicit declaration
reports** (78 new), **141 closed reports total**, **47 compiled canonical
sources / 48 objects**. Complete recursive VM kernel checking has exactly the
same context summary as a freshly compiled pristine upstream
`723cf2ec61c737ae82ba33d2e7db44f650122b0e`: inherited dependent functional
extensionality only, no type-in-type, unsafe fixpoint or assumed positivity.
All explicit new reports are closed.

The actual result is native tower construction and a boundary for the tested
prefix motives. It does not complete native domain closure or internal
consistency; [BLOCKER.md](BLOCKER.md) states the mathematical scope.

## Commands and environment

The [versions](acceptance/versions.json) are Rocq 9.2.0, OCaml 4.14.2,
Dune 3.23.1, Equations 1.3.2+9.2 and Stdlib 9.1.0. The source-only snapshot
uses the original library names. Its 165 canonical inputs were compared with
the live tree; the actual target compiles their 47-source dependency closure.
The generated audit covers every column-zero declaration of the five modules;
generated constructors and all transitive dependencies are recursively checked.

The repository-wide Dune workspace has duplicate archived package declarations,
as already recorded by the preceding gate. Checks use an isolated source
snapshot and the **unchanged** `tools/check-rocq-dev.sh`; CI and old archives
were not modified. The driver's generic “incremental” wording does not claim
freshness. Freshness here is established separately by the source-only freeze
and previously nonexistent absolute acceptance build directory.

Focused checks used:

```sh
python3 _build/native-tower-domain-20261109/check.py LABEL MODULE
```

[All 14 attempts](feedback-index.json) are retained: six successes and eight
nonzero exits, with no timeouts. `native01` failed before compiler launch
because the preparation script expected `libraries` instead of `theories`.
`native02` spent 89.892384 s including cold dependencies and then failed at
missing argument type annotations; this was not a timeout. `realization01`
was missing the external-domain dependency in the snapshot. Subsequent
realization failures were ordinary import, spine, lemma-name and rewriting
errors, all fixed before acceptance. The `native03` completed result/log was
recovered after context compaction; its original tool reply was truncated,
and no original retrieval receipt is invented. Fresh final verification
covers all final source versions.

Acceptance preparation first rejected the copied old generated audit as a
noncanonical live source, before any compiler launch. The [failure](preparation-failure/failure.json)
and original script are retained. Preparation was corrected to exclude that
unrelated generated directory; no proof or checker condition was weakened.

Fresh acceptance used:

```sh
python3 _build/native-tower-domain-20261109/prepare-acceptance.py
python3 _build/native-tower-domain-20261109/run-acceptance.py fresh
python3 _build/native-tower-domain-20261109/run-acceptance.py kernel
python3 _build/native-tower-domain-20261109/run-acceptance.py pristine-build
python3 _build/native-tower-domain-20261109/run-acceptance.py pristine-kernel
python3 _build/native-tower-domain-20261109/finalize.py
```

Each kernel stage required its own build's retrieved completion. Pristine
build/kernel ran independently of the candidate kernel. Limits were 300 s
for candidate build/kernel and 120 s for each pristine stage. Exact command
arrays, starts, process completion times, measured durations and actual tool
completions are retained under `acceptance/`.

| Stage | Exit | Measured seconds | Retrieved completion |
| --- | ---: | ---: | --- |
| Fresh build and reports | 0 | 112.470222 | [a29c33](acceptance/fresh.tool-completion.json) |
| Full recursive VM kernel | 0 | 79.591981 | [c865a5](acceptance/kernel.tool-completion.json) |
| Fresh pristine build | 0 | 2.676553 | [56ac59](acceptance/pristine-build.tool-completion.json) |
| Fresh pristine kernel | 0 | 6.051371 | [f0bf3f](acceptance/pristine-kernel.tool-completion.json) |

## Preservation and limits

All 2,421 pre-existing proof-file hashes are unchanged; four additions give
2,425 current proofs. All compiled objects are unchanged by kernel checking.
Dune is exactly four module insertions and the new audit alias; removing those
insertions reproduces the baseline hash. Original core/ZFC sources, the
note/PDF, root toolchain configuration, incremental driver and Git
HEAD/index/staged bytes are preserved. No commit or push was performed.

The [source map](source-map.json) identifies each final addition. Feedback
source/script versions are stored once by hash, with per-attempt logs and
commands. Archived Dune text has a `.txt` extension, so this gate adds no
package declarations to the live Dune workspace. This is a dependency-closure
audit, **not full repository CI**. The full native-domain/soundness roadmap
stage remains open. No checker from this gate remains active.
