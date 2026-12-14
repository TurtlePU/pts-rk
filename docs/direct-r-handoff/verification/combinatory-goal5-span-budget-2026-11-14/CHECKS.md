# Verification: retained spans and classifier obstruction

**Stage 2 remains open.** Four modules establish retained-span substitution
and type comparison, exact classifier erasure, and an unbounded counterexample
to a support-only classifier invariant. This does not prove the EA goal
unattainable. [Construction and exact scope](CONSTRUCTION.md).

| Fresh stage | Exit | Wall seconds |
| --- | ---: | ---: |
| [fresh](acceptance/fresh.command.json) | 0 | 51.355390 |
| [kernel](acceptance/kernel.command.json) | 0 | 12.272721 |
| [pristine-build](acceptance/pristine-build.command.json) | 0 | 2.862855 |
| [pristine-kernel](acceptance/pristine-kernel.command.json) | 0 | 6.404925 |

The [accepted result](acceptance/final.json) records 61
explicit declarations, 113 total closed reports,
37 canonical sources and 38 objects.
All four stage completions were retrieved. Their raw tool receipts and receipt
recording timestamps are retained alongside command, result and log files.
Launch, process completion and receipt recording are distinct times.
The [declaration inventory](acceptance/declarations.json) and
[source map](source-map.json) fix coverage. Unchanged snapshots are reused from
preceding archives; each candidate source/script version is stored once.
The fresh build used a new absolute directory, source-only snapshots and no
seeded objects.

The recursive VM kernel context equals a separately freshly built pristine
revision `723cf2ec61c737ae82ba33d2e7db44f650122b0e`: inherited dependent functional
extensionality only, predicative Set, no unsafe fixpoints, assumed positivity
or type-in-type. All 61 explicitly audited new
declarations are closed under the global context. This is dependency-closure
acceptance, **not whole-repository CI**. Existing CI was not weakened.

Pinned [versions](acceptance/versions.json): Rocq 9.2, OCaml 4.14.2, Dune 3.23.1
and rocq-equations 1.3.2+9.2. The unchanged `tools/check-rocq-dev.sh` drives
feedback and fresh compilation. [Audit protocol](support/audit.py) records
preservation, recursive checking and the pristine comparison.
The pristine [source map](pristine-source-map.json) avoids duplicate snapshots.
Historical paths retain their actual `_build/consistency-span-budget-20261114`
locations.

[Feedback history](feedback-index.json): 28 attempts, 6 passes, 21 ordinary
compiler failures and one 120-second timeout (`obstruction-09`). Every run's
completion was actually retrieved before another proof edit/check. Feedback
acknowledgements were recorded afterwards and explicitly distinguish their
recording times from retrieval times. No source/dependency changed during a
check; all preservation assertions passed.

The `-time` log localizes the timeout to direct VM evaluation of the classifier
through its dependent proof fields. `reconstruct_erases` instead proves exact
agreement with raw-data execution. The final obstruction uses an induction
for all depths; the temporary finite computation was removed. This is not a
proved whole-transform runtime bound or an EA deduction.

All 2,537 prior Rocq/Agda/MM0 proof files are unchanged. Four additions
give 2,541. Dune registers these modules and adds
`certificate-span-budget-audit` to the existing audit. Git HEAD, index and
staged bytes are unchanged. No staging, commit or push. The
[turn-scoped patch](changes.patch) records Dune and handoff/roadmap edits.
The note/PDF are unchanged and were not rebuilt. No checker job remains active.

The next mathematical gate requires classifier/substitution depth or source
provenance in the retained-span bound, or a different classifier construction.
The exact A, C, cut target, J and producer are unchanged. Actual EA bounded
soundness and the exact cut deduction remain open; H transfer and Hilbert/MM0
export remain later stages.
