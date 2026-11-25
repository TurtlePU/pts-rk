# Verification: certificate transport

**Stage 2 remains open.** Eight modules construct native original-certificate
rank transport and bounded parallel erasure. The complete original-input
resource bound and the actual EA bounded-soundness/cut deductions are absent.
[Construction and precise quantitative gap](CONSTRUCTION.md).

| Fresh stage | Exit | Wall seconds |
| --- | ---: | ---: |
| [fresh](acceptance/fresh.command.json) | 0 | 56.520126 |
| [kernel](acceptance/kernel.command.json) | 0 | 12.050753 |
| [pristine-build](acceptance/pristine-build.command.json) | 0 | 2.933412 |
| [pristine-kernel](acceptance/pristine-kernel.command.json) | 0 | 6.290124 |

The [accepted result](acceptance/final.json) records 69 explicit declarations,
146 total closed reports, 47 canonical sources and 48 objects. Every attached
stage completion was retrieved; the raw tool receipts and their recording
timestamps are retained next to command, result and log files. Launch time,
process completion time and receipt recording time are separate fields.
The [declaration inventory](acceptance/declarations.json) and
[source map](source-map.json) fix coverage. Unchanged dependency snapshots are
reused from the preceding archives; each new candidate source version is
stored once. The fresh build used a new absolute build directory, a source-only
snapshot and no seeded objects.

The recursive VM kernel context equals the separately freshly built pristine
revision `723cf2ec61c737ae82ba33d2e7db44f650122b0e`: inherited dependent functional
extensionality only, predicative Set, and no unsafe fixpoints, assumed
positivity or type-in-type. All 69 explicitly printed new declarations are
closed under the global context. This is dependency-closure acceptance,
**not whole-repository CI**. No existing CI target was removed or weakened.

Pinned [versions](acceptance/versions.json): Rocq 9.2, OCaml 4.14.2, Dune 3.23.1,
and rocq-equations 1.3.2+9.2. The unchanged `tools/check-rocq-dev.sh` drives
feedback and fresh compilation. [Audit protocol](support/audit.py) records
preparation, source and Git preservation, recursive checking and comparison.
The pristine [source map](pristine-source-map.json) avoids duplicate snapshots.
Historical command paths retain their actual `_build/consistency-stage2-20261114`
locations.

[Feedback history](feedback-index.json): 21 attempts, 8 passing, 11 ordinary
compiler failures, one Dune workspace-lock failure and one invalidated run.
In `erase-01`, a dependency was edited before the active run's completion was
retrieved; the preservation assertion rejected that run. The overlapping
`erase-02` hit Dune's lock. Both completions were then retrieved, and all later
checks ran sequentially. These attempts are retained and are not acceptance
evidence. No timeout or lost completion occurred. Earlier feedback receipts
were recorded after their returned tool output was inspected, with that fact
explicitly stated; their timestamps are not invented original retrieval times.

All 2,529 prior Rocq/Agda/MM0 proof files are unchanged. Eight additions give
2,537 files. Dune registers them and adds `certificate-transport-audit` to the
existing audit. Git HEAD, index and staged bytes are unchanged. No staging,
commit or push. The [turn-scoped patch](changes.patch) records the Dune and
handoff/roadmap edits. The research note/PDF are unchanged and were not rebuilt.
No checker job remains active.

The next proof obligation is to carry short parallel evidence through the
complete typed construction and prove its original-input bound. Numerical
coding/work bounds and actual EA deductions follow. The exact source A, C,
cut target and J are unchanged; H transfer and Hilbert/MM0 export remain later
stages.
