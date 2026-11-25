# Fresh verification: source coherence and finite payload-cache paths

**Step 2 remains active and unfinished.** This checkpoint proves source-local grade comparisons and finite payload-cache
initialization/transport, including arbitrary finite weak paths.
[Construction and exact limitations](CONSTRUCTION.md).

| Fresh stage | Exit | Wall seconds |
| --- | ---: | ---: |
| [fresh](acceptance/fresh.command.json) | 0 | 129.778302 |
| [kernel](acceptance/kernel.command.json) | 0 | 14.701274 |
| [pristine-build](acceptance/pristine-build.command.json) | 0 | 2.783166 |
| [pristine-kernel](acceptance/pristine-kernel.command.json) | 0 | 6.029301 |

The [accepted result](acceptance/final.json) records 63
explicit declarations, 264 closed reports,
88 canonical sources and 89 objects.
All four stage completions were retrieved and their exact tool responses saved.
Fresh compilation used a source-only snapshot and a new absolute build directory.
The [declaration inventory](acceptance/declarations.json), [source map](source-map.json)
and [pinned versions](acceptance/versions.json) fix the coverage and environment.

Recursive VM kernel assumptions match the separately freshly built pristine
`723cf2ec61c737ae82ba33d2e7db44f650122b0e` exactly: inherited dependent functional
extensionality only, predicative Set, no unsafe fixpoints, assumed positivity
or type-in-type. Every explicitly audited declaration is closed. This is
focused dependency-closure acceptance, **not complete repository CI**.

The [feedback index](feedback-index.json) retains 31 runs with exit
counts `{"0": 15, "1": 16}`. All commands, per-version sources,
compiler logs, results and raw tool receipts are saved, including ordinary
compiler failures. No timeout occurred in this group. Dependencies and prior
proofs were stable throughout each run. Fresh launch, process completion and
result retrieval are distinct events; intervening reasoning time is not
compiler runtime. The fresh-build retrieval record states that distinction.

All 2,557 prior proof files and Git HEAD/index/staged bytes are preserved;
nine additions give 2,566. Dune adds only the nine
registrations and `certificate-source-coherence-audit`. No commit or push.
A/C/J, the checker, producer, original PTS, note/PDF and CI are unchanged.
The [checkpoint patch](changes.patch) records documentation and Dune edits.
Unchanged source versions are reused from earlier archives; new source and
script versions are stored once. Historical paths retain their actual
`_build/consistency-source-coherence-20261115` locations.

No checker process remained active at finalization. Supplied-tower comparison,
quantitative reachable-state grade coherence and actual EA deductions remain outstanding;
this is an intermediate checkpoint in the active user request.
