# Fresh verification: source depth and bounded beta transport

**Stage 2 remains open.** Eight modules establish local classifier bounds,
full-source initialization and one dependent beta transport with bounded
actual equality witnesses. [Construction and scope](CONSTRUCTION.md).

| Fresh stage | Exit | Wall seconds |
| --- | ---: | ---: |
| [fresh](acceptance/fresh.command.json) | 0 | 67.275588 |
| [kernel](acceptance/kernel.command.json) | 0 | 14.152349 |
| [pristine-build](acceptance/pristine-build.command.json) | 0 | 3.610262 |
| [pristine-kernel](acceptance/pristine-kernel.command.json) | 0 | 6.457409 |

The [accepted result](acceptance/final.json) records 71
explicit declarations, 198 total closed reports,
66 canonical sources and 67 objects.
Every fresh stage completed with exit zero and its exact tool response was
retrieved and saved before finalization. The [declaration inventory](acceptance/declarations.json)
and [source map](source-map.json) fix coverage. Compilation used a fresh absolute
build directory and source-only snapshots, with no seeded objects.

The recursive VM kernel context exactly matches a separately freshly built
pristine `723cf2ec61c737ae82ba33d2e7db44f650122b0e`: inherited dependent functional
extensionality only, predicative Set, no unsafe fixpoints, assumed positivity
or type-in-type. All explicitly audited new declarations are closed. This is
focused dependency-closure acceptance, **not full repository CI**.
Pinned [versions](acceptance/versions.json) and the unchanged incremental
driver are recorded by the [audit protocol](support/audit.py).

The [feedback index](feedback-index.json) records 39 checks with
exit counts `{"0": 11, "1": 27, "124": 1}`. The 120s `source-depth-03`
timeout occurred in a repeating Ltac collector; the final finite collector
and explicit numerical bound construction passed. Feedback source/dependency
preservation passed throughout. The first failed `classifier-01` check has
its command, source, log and result but no separately saved raw tool receipt;
the timeout receipt is abbreviated. These limitations do not affect the four
complete fresh-acceptance receipts.

Launch, process completion and receipt recording are separate events.
Fresh compilation completed before its result was retrieved; the intervening
reasoning time is not attributed to the compiler. Stage retrieval records
are retained with the raw command/result/log/response files.

All 2,541 prior proof files and Git HEAD/index/staged bytes are preserved;
eight additions give 2,549. Dune adds only the eight
module registrations and `certificate-transport-depth-audit`. No commit or
push. The note/PDF, checker, producer, A/C/J and existing CI are unchanged.
The [checkpoint patch](changes.patch) records the Dune and documentation edits.
Each unchanged source snapshot is reused from a preceding archive; each new
source/script version is stored once. Historical paths retain their actual
`_build/consistency-transport-depth-20261115` locations.

This is an intermediate checkpoint in the active request. Repeated transport,
the quantitative grade obligations and actual EA bounded-soundness and cut
deductions remain open. No active checker process remained at finalization.
