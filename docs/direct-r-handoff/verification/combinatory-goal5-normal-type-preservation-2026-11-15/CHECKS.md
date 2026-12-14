# Fresh verification: normal-type renaming and classifier extraction

**Step 2 remains active and unfinished.** This checkpoint proves renaming, weakening and classifier extraction in the auxiliary finite typing representation.
[Construction and exact limitations](CONSTRUCTION.md).

| Fresh stage | Exit | Wall seconds |
| --- | ---: | ---: |
| [fresh](acceptance/fresh.command.json) | 0 | 13.836906 |
| [kernel](acceptance/kernel.command.json) | 0 | 11.453027 |
| [pristine-build](acceptance/pristine-build.command.json) | 0 | 3.451156 |
| [pristine-kernel](acceptance/pristine-kernel.command.json) | 0 | 6.264727 |

The [accepted result](acceptance/final.json) records 29
explicit declarations, 117 closed reports,
40 canonical sources and 41 objects.
All four stage completions were retrieved and their exact tool responses saved.
Fresh compilation used a source-only snapshot and a new absolute build directory.
The [declaration inventory](acceptance/declarations.json), [source map](source-map.json)
and [pinned versions](acceptance/versions.json) fix the coverage and environment.

Recursive VM kernel assumptions match the separately freshly built pristine
`723cf2ec61c737ae82ba33d2e7db44f650122b0e` exactly: inherited dependent functional
extensionality only, predicative Set, no unsafe fixpoints, assumed positivity
or type-in-type. Every explicitly audited declaration is closed. This is
focused dependency-closure acceptance, **not complete repository CI**.

The [feedback index](feedback-index.json) retains 13 runs with exit
counts `{"0": 4, "1": 9}`. All commands, per-version sources,
compiler logs, results and raw tool receipts are saved, including ordinary
compiler failures. No timeout occurred. Dependencies and prior
proofs were stable throughout each run. Fresh launch, process completion and
result retrieval are distinct events; intervening reasoning time is not
compiler runtime. The raw completion receipts record retrieval separately.

All 2,578 prior proof files and Git HEAD/index/staged bytes are preserved;
four additions give 2,582. Dune adds only the four
registrations and `normal-type-preservation-audit`. No commit or push.
A/C/J, the checker, producer, original PTS, note/PDF and CI are unchanged.
The [checkpoint patch](changes.patch) records documentation and Dune edits.
Unchanged source versions are reused from earlier archives; new source and
script versions are stored once. Historical paths retain their actual
`_build/consistency-normal-type-preservation-20261115` locations.

No checker process remained active at finalization. Substitution preservation and all-source admission of the auxiliary typing data, the
original-source supplied-tower bound and actual EA deductions remain outstanding;
this is an intermediate checkpoint in the active user request.
