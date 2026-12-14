# Fresh verification: cached parallel transport and local grade counterparts

**Step 2 remains active and unfinished.** This checkpoint proves bounded original parallel transport and local grade counterparts,
including finite parallel paths.
[Construction and exact limitations](CONSTRUCTION.md).

| Fresh stage | Exit | Wall seconds |
| --- | ---: | ---: |
| [fresh](acceptance/fresh.command.json) | 0 | 83.015250 |
| [kernel](acceptance/kernel.command.json) | 0 | 13.489361 |
| [pristine-build](acceptance/pristine-build.command.json) | 0 | 2.987075 |
| [pristine-kernel](acceptance/pristine-kernel.command.json) | 0 | 5.990630 |

The [accepted result](acceptance/final.json) records 52
explicit declarations, 210 closed reports,
69 canonical sources and 70 objects.
All four stage completions were retrieved and their exact tool responses saved.
Fresh compilation used a source-only snapshot and a new absolute build directory.
The [declaration inventory](acceptance/declarations.json), [source map](source-map.json)
and [pinned versions](acceptance/versions.json) fix the coverage and environment.

Recursive VM kernel assumptions match the separately freshly built pristine
`723cf2ec61c737ae82ba33d2e7db44f650122b0e` exactly: inherited dependent functional
extensionality only, predicative Set, no unsafe fixpoints, assumed positivity
or type-in-type. Every explicitly audited declaration is closed. This is
focused dependency-closure acceptance, **not complete repository CI**.

The [feedback index](feedback-index.json) retains 18 runs with exit
counts `{"0": 7, "1": 10, "124": 1}`. All commands, per-version sources,
compiler logs, results and raw tool receipts are saved, including ordinary
compiler failures. One 120-second timeout occurred in the beta support arithmetic. Rocq -time localized it; clearing irrelevant hypotheses made the full instruction proof pass in 2.775127 seconds. Dependencies and prior
proofs were stable throughout each run. Fresh launch, process completion and
result retrieval are distinct events; intervening reasoning time is not
compiler runtime. The fresh-build retrieval record states that distinction.

All 2,566 prior proof files and Git HEAD/index/staged bytes are preserved;
five additions give 2,571. Dune adds only the five
registrations and `certificate-parallel-transport-audit`. No commit or push.
A/C/J, the checker, producer, original PTS, note/PDF and CI are unchanged.
The [checkpoint patch](changes.patch) records documentation and Dune edits.
Unchanged source versions are reused from earlier archives; new source and
script versions are stored once. Historical paths retain their actual
`_build/consistency-parallel-transport-20261115` locations.

No checker process remained active at finalization. Supplied-tower comparison,
the original-source transport recurrence and actual EA deductions remain outstanding;
this is an intermediate checkpoint in the active user request.
