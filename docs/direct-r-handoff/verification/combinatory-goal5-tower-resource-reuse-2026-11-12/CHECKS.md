# Verification — 12 November 2026

[Fresh acceptance](acceptance/final.json) passes: **170 explicit public
reports**, 264 total closed reports, **54 compiled canonical sources / 55
objects**, full recursive VM kernel checking and exact fresh-pristine context
comparison. All 2,425 prior proof hashes are unchanged; eight additions give
2,433 proof files. Original typing/rank rules, note/PDF, pinned driver and Git
HEAD/index/staged bytes are preserved. Dune has only the exact eight-module
and audit-alias insertion. No staging, commit or push; no gate checker remains
active.

The only transitive axiom is inherited dependent functional extensionality,
identical to pristine `723cf2ec61c737ae82ba33d2e7db44f650122b0e`.
The context reports no unsafe fixpoints, type-in-type or assumed positivity.
All eight new modules' explicit reports are closed. The public-declaration
inventory is [retained](acceptance/declarations.json), along with exact
[compiled-source](acceptance/compiled-sources.json) and
[object](acceptance/compiled-objects.json) maps.

## Acceptance commands and timing

Each launch command, exit, completion and actual tool retrieval is recorded
separately. All four retained completion bodies exactly match their persisted
process results. Times below are the runner's monotonic elapsed seconds;
retrieval delays are not counted as compiler work.

| Stage | Exit | Seconds | Launched UTC | Process completed UTC | Retrieved by UTC |
| --- | ---: | ---: | --- | --- | --- |
| fresh | 0 | 137.635789 | [2026-11-12T04:25:47.170172+00:00](acceptance/fresh.command.json) | [2026-11-12T04:28:04.808007+00:00](acceptance/fresh.result.json) | [2026-11-12 04:28:53 UTC](acceptance/fresh.tool-completion.json) |
| kernel | 0 | 108.652301 | [2026-11-12T04:28:53.948846+00:00](acceptance/kernel.command.json) | [2026-11-12T04:30:42.602931+00:00](acceptance/kernel.result.json) | [2026-11-12 04:31:10 UTC](acceptance/kernel.tool-completion.json) |
| pristine-build | 0 | 3.213006 | [2026-11-12T04:31:11.007854+00:00](acceptance/pristine-build.command.json) | [2026-11-12T04:31:14.221270+00:00](acceptance/pristine-build.result.json) | [2026-11-12 04:31:34 UTC](acceptance/pristine-build.tool-completion.json) |
| pristine-kernel | 0 | 6.585524 | [2026-11-12T04:31:34.771139+00:00](acceptance/pristine-kernel.command.json) | [2026-11-12T04:31:41.357085+00:00](acceptance/pristine-kernel.result.json) | [2026-11-12 04:32:28 UTC](acceptance/pristine-kernel.tool-completion.json) |

Commands are executed by the preserved [stage runner](support/run-acceptance.py):

```sh
python3 _build/tower-resource-reuse-20261112/run-acceptance.py fresh
python3 _build/tower-resource-reuse-20261112/run-acceptance.py kernel
python3 _build/tower-resource-reuse-20261112/run-acceptance.py pristine-build
python3 _build/tower-resource-reuse-20261112/run-acceptance.py pristine-kernel
```

The linked command JSON files contain the complete expanded argv, absolute
paths and pinned environment. Fresh output uses a new absolute build
directory; kernel checking uses `rocq check -o -bytecode-compiler yes` on the
complete dependency closure, without admissions/skips. Pristine sources are
recovered and hash-checked against the immutable upstream Git revision.
Toolchain: Rocq 9.2, Equations 1.3.2+9.2, Dune 3.23.1, OCaml 4.14.2;
[exact commands/output](support/versions.json).

## Focused edit/check loop

The unchanged `tools/check-rocq-dev.sh` runs in an isolated canonical source
workspace. Its initially cold cache is reused within this continuation.
This avoids the root workspace's pre-existing duplicate archived Dune
package declarations; no CI script or historical package is changed.
The 18 focused attempts include 12 successes and six compiler failures,
with no timeout. Every command, exit, elapsed time, exact source version
and raw log is in [feedback-index.json](feedback-index.json).

The failed attempts were `realization01` (unconstrained term parameters),
`realization02` (arithmetic rewrite location), `open01` (assembler-success
proof argument), `counts01` (schema name-list inference), `counts02`
(unresolved success-proof metavariables) and `counts03` (missing relation
instance import). Each first error was fixed before continuing that module.
All final source versions pass the fresh acceptance above.

Sixteen focused tool completion bodies are retained. The original full tool
bodies for `iteration01` and `open01` were not separately persisted; their
runner logs/results and source hashes are retained, and both completions were
retrieved in the session. No substitute tool receipt is invented. This does
not affect any fresh acceptance stage, all of whose original tool completions
are retained and checked.

## Scope and preservation

This is dependency-closure verification, **not full repository CI**. The
source-only snapshot contains 173 canonical source files, of which the exact
54-file closure above was compiled and recursively checked. Source versions
are stored once by hash. Archived Dune files use `.txt`, and no generated
object/cache is archived. [Source map](source-map.json),
[baseline mapping](baseline-map.json), [finalizer](support/finalize.py).

The resource-reuse construction, standard iteration counts and generic U4
invariant state are complete. The broader native-domain/soundness stage and
goal 5 are not complete: actual native checker preservation/admission,
required arithmetic/domain comparisons and the final consistency inhabitant
remain. [Construction](CONSTRUCTION.md), [remaining steps](NEXT.md).
