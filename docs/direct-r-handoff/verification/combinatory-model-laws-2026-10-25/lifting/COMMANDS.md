# Common normal-model lifting

Frozen source: `theories/CombinatoryLogic-rk/agda/NormalizedModelLifting.agda`,
78 lines, SHA256
`a51dac9210ca9f3def9232cb9360431c17187824761261205f34d27e4f54bf01`.
It is byte-identical to the successful attempt 28 snapshot.

## Scope and boundary

`pair-images` computes the images of an ordinary guarded semantic pairing.
`projection-image` proves the normalized composition/weakening image equation
over arbitrary native contexts. `Lift.lift-as-pair` identifies native lifting
with pairing over composition with **projection**, for any valid ranked guard.
The existing `NormalizedModelComprehension.liftType` constructs this guard.
`Lift.Pi-sub-pair` gives dependent-product naturality using this derived pairing.

The literal QIIRT uses `fstS id`, which already equals projection by the checked
`fst-id` theorem. The new module does **not** package the further instantiated
adapter or its product equation: attempts to elaborate those exact formulas
were stopped for cost, not rejected as mathematical contradictions. Native
logical laws and all preceding proof modules are unchanged. This is not a safe
QIIRT recursor, native interpretation of every constructor, completeness result
or binder-free normalizer. No axiom, termination override or disabled check is
used.

## Reproduction

The immutable drivers are `CHECK.sh`, `PROBE.sh`, `TRACE.sh`, and `TRACE20.sh`.
All invocations below are from the repository root with the driver path prefix
`docs/direct-r-handoff/verification/combinatory-model-laws-2026-10-25/lifting/`.
Each run copies all Agda sources, uses separate `AGDA_DIR`/`XDG_DATA_HOME`, and
retains its exact expanded argument vector, source hashes, complete compiler
log, UTC start/end times, exit code and checked module snapshot. A numerical
probe argument takes exactly that many source lines in the copied tree; `full`
takes the full module. No running driver or copied source was edited.

Compiler `/tmp/pts-rk-agda-2.8.0.MvVO53/agda`, version `2.8.0-3d04bac`, with
the Cubical checkout recorded in `cubical-commit.txt`. Every run uses `--safe
--no-default-libraries` and a 3 GiB RTS heap limit. Incremental runs copy the
preceding fresh 90-module dependency interfaces from
`/tmp/pts-rk-combinatory-agda.sA2u0j/source`. Fresh runs additionally use
`--ignore-interfaces`. Scratch tree: `/tmp/pts-rk-model-lifting.wIrL1L`.

| Attempt | Invocation | Result and scope |
| --- | --- | --- |
| 01 | `CHECK.sh 01 incremental` | Exit 42: missing parenthesis; repaired. |
| 02 | `CHECK.sh 02 incremental` | Exit 42: reserved identifier `variable`; renamed. |
| 03 | `CHECK.sh 03 incremental` | Exit 42: missing `Context` import; repaired. |
| 04 | `CHECK.sh 04 incremental` | Exit 42: missing `Term` import; repaired. |
| 05 | `CHECK.sh 05 incremental` | Exit 143: diagnostic stopped after 63 s. |
| 06 | `PROBE.sh 06 50` | Exit 0: generic native proof prefix, 2 s. |
| 07 | `PROBE.sh 07 72` | Exit 143: concrete guard alias prefix, 96 s. |
| 08 | `CHECK.sh 08 incremental` | Exit 143: typed-pair native adapter, 70 s. |
| 09 | `PROBE.sh 09 65` | Exit 42: prefix ended after a signature; no missing proof was accepted. |
| 10 | `PROBE.sh 10 68` | Exit 42: same diagnostic prefix-boundary error. |
| 11 | `PROBE.sh 11 64` | Exit 0: model context/base/variable prefix, 2 s. |
| 12 | `PROBE.sh 12 67` | Exit 0: guard type prefix, 3 s. |
| 13 | `CHECK.sh 13 incremental` | Exit 143: full native-record equality adapter, 81 s. |
| 14 | `PROBE.sh 14 70` | Exit 0: derived-pair constructor prefix, 2 s. |
| 15 | `CHECK.sh 15 incremental` | Exit 0: projection lift equality, 34 s. |
| 16 | `TRACE.sh 16 full` | Exit 0: same equality with `-v tc:10`, 32 s. |
| 17 | `CHECK.sh 17 incremental` | Exit 0: split pair-image proof, 32 s. |
| 18 | `CHECK.sh 18 incremental` | Exit 143: literal `fstS id` and product adapters, 199 s. |
| 19 | `PROBE.sh 19 125` | Exit 143: literal-adapter prefix, 142 s. |
| 20 | `CHECK.sh 20 incremental` | Exit 143: literal guard and adapters, 215 s. |
| 21 | `TRACE20.sh 21 full` | Exit 143: `-v tc:20` diagnostic, 85 s. |
| 22 | `PROBE.sh 22 94` | Exit 143: composition/`fst-id` prefix, 101 s. |
| 23 | `PROBE.sh 23 38` | Exit 0: generic pair-congruence prefix, 2 s. |
| 24 | `CHECK.sh 24 incremental` | Exit 143: direct cubical composition path, 108 s. |
| 25 | `CHECK.sh 25 incremental` | Exit 143: direct restricted-identity images and guard, 85 s. |
| 26 | `CHECK.sh 26 incremental` | Exit 143: direct literal adapter without guard alias, 174 s. |
| 27 | `PROBE.sh 27 112` | Exit 143: same literal adapter before product laws, 157 s. |
| 28 | `CHECK.sh 28 incremental` | Exit 0, 11:16:13–11:17:28 UTC: frozen 78-line module, including `Pi-sub-pair`. |
| 29 | `CHECK.sh 29 fresh` | Exit 143, 11:17:37–11:18:26 UTC: superseded 71-line subset; stopped to restore the already successful full module. |
| 30 | `CHECK.sh 30 fresh` | Exit 0, 11:18:26–11:23:33 UTC (307 s): frozen 78-line module and complete fresh safe import closure, zero warnings. |

Exit 143 means an explicit SIGTERM for diagnostic/resource control, not a
compiler proof error. Attempts 15, 16 and 28 completed successfully before
attempted termination; the subsequent `kill` commands found no process and
did not change their successful outcomes. The successful proof avoids comparing
entire native proof records: it proves image equality first. Optional slow
formulations remain in immutable snapshots only, not in public sources.

`ARCHIVE.sh` copies completed attempts without interfaces, dependency trees or
unrelated files, compares copied bytes, and produces `archive.sha256` plus its
verification log. `final-source.sha256` records the live frozen source.
`FINAL.sh` passed after attempt 30: live source, successful incremental snapshot,
fresh snapshot and copied checked source agree byte-for-byte. Its source-safety
and fresh-log scans pass. The exact final check is retained in `final-check.log`.
