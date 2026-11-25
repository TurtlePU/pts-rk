# Verification: bounded conversion and certificate inversion

The four new modules pass fresh source-only compilation, complete recursive
kernel checking and exact fresh-pristine assumption comparison. This verifies
native bounded witnesses; stage 2's typed transport and actual EA deductions
remain open. [Construction and limitations](CONSTRUCTION.md).

| Fresh stage | Exit | Wall seconds |
| --- | ---: | ---: |
| [fresh](acceptance/fresh.command.json) | 0 | 51.295170 |
| [kernel](acceptance/kernel.command.json) | 0 | 11.564822 |
| [pristine-build](acceptance/pristine-build.command.json) | 0 | 2.817727 |
| [pristine-kernel](acceptance/pristine-kernel.command.json) | 0 | 6.073616 |

The [accepted result](acceptance/final.json) records 72 explicit declarations,
120 total closed reports, 37 canonical sources and 38 objects. Every stage's
attached process completion was retrieved and retained beside its log.
The [declaration inventory](acceptance/declarations.json) and
[source map](source-map.json) fix the coverage. The unchanged 33 dependencies
reuse their archived source snapshots; each new source version is stored once.
The fresh build itself used a new absolute build directory and source-only
snapshot, with no seeded objects.

The kernel context equals the separately freshly built pristine revision
`723cf2ec61c737ae82ba33d2e7db44f650122b0e`: inherited dependent functional
extensionality only, predicative Set, and no unsafe fixpoints, assumed
positivity or type-in-type. All 72 explicitly printed new declarations are
closed under the global context. No existing CI target was removed or weakened.
This is dependency-closure acceptance, not whole-repository CI.

The pinned [versions](acceptance/versions.json) are Rocq 9.2, OCaml 4.14.2,
Dune 3.23.1 and rocq-equations 1.3.2+9.2. The unchanged
`tools/check-rocq-dev.sh` drives both feedback and fresh compilation.
[support/audit.py](support/audit.py) contains the exact preparation, checking
and finalization protocol. Each stage's command JSON records the full argument
vector, environment and launch time; result JSON records process completion
and exit; tool-completion JSON records retrieval. Historical command paths
retain their actual `_build/consistency-type-transport-20261113` location.

[Incremental history](feedback-index.json): 20 attempts, 7 passing and 13
ordinary compiler failures. No timeout, crash or lost completion occurred.
Feedback used the driver's reusable source-built cache and Rocq `-time`;
its cached reports are not used as fresh acceptance evidence. Logs, exact
candidate versions, dependency maps and runner versions are retained.

All 2,525 prior Rocq/Agda/MM0 proof files are byte-for-byte preserved. Four
new modules give 2,529 files; Dune adds their registration and the
`bounded-conversion-audit` alias to the existing audit. Git HEAD, index and
staged bytes are unchanged. No staging, commit or push was performed.
The [turn-scoped changes](changes.patch) record Dune and handoff/roadmap edits.
The research note/PDF are unchanged and were not rebuilt.

**Remaining:** bounded typed stability and its original-input witness bounds,
numerical coding/costs for the new traces, then independent EA bounded
soundness and the exact cut sentence. First-order H transfer, the specified
J interpretation and the final PTS/Hilbert/MM0 theorem remain later stages.
