# Literal weakening adapter evidence

Scope: new `NormalizedModelLiteralLifting.agda` only. The existing 78-line
`NormalizedModelLifting.agda` is unchanged. No previous source, archive,
aggregate, note, or shared handoff document was edited by this worker.

The accepted addition proves the `fstS id` versus projection composition
equation, generic guarded pairing congruence, generic typing-guard transport,
and generic product reindexing congruence. `Lift.base-path` specializes the
first equation to the actual normalized declaration `subTy A σ`; its inferred
type is `base ≡ P.base`. `_` here requests ordinary type inference; it is not
an unsolved hole, and the safe compiler still rejects unresolved metas.
The complete literal lift-as-pair and corresponding product law remain open.
Only the earlier projection-derived pairing/product laws are established.

## Reproducible checks

Working directory: `/Users/akuklev/air/pts-rk`.
Driver (unchanged throughout):
`docs/direct-r-handoff/verification/combinatory-quotient-laws-2026-10-25/lifting/CHECK.sh`.
Each invocation first copied every live Agda source into a distinct immutable
scratch directory, then optionally truncated only that private copied target
to the specified prefix. Incremental checks copied the completed fresh94
interfaces from `/tmp/pts-rk-combinatory-agda.jlPWHp/source`; fresh checks used
`--ignore-interfaces`. Separate Agda/XDG directories isolate local interfaces.
Each attempt retains its exact compiler command, UTC start/end, exit status,
full log, target source snapshot, and SHA256 manifest of all copied sources.
No interface or dependency-source copies are committed.

The commands below abbreviate the driver path as `CHECK.sh` only in this
table; the actual executed command was `bash` followed by its full
repository-relative path above and the displayed arguments.

| Invocation | Outcome | Content |
| --- | --- | --- |
| `CHECK.sh 01 incremental 30` | 42 | Initial generic pairing congruence: unresolved family/endpoints in `isProp→PathP`. |
| `CHECK.sh 02 incremental 33` | 0 | Explicit family/endpoints fix; two generic lemmas. |
| `CHECK.sh 03 incremental` | 143 | Full explicit literal adapter, stopped for elaboration cost. |
| `CHECK.sh 04 incremental` | 143 | Added independent guard/product congruences; full adapter still slow. |
| `CHECK.sh 05 incremental 58` | 143 | Isolated explicit concrete `base ≡ P.base` annotation still slow. |
| `CHECK.sh 06 incremental 58` | 0 | Same concrete instance with inferred type, all four generic laws. |
| `CHECK.sh 07 incremental` | 143 | Full adapter with inferred base equation; stopped for elaboration cost beyond the accepted prefix. |
| `CHECK.sh 08 incremental` | 143 | Inferred guard/pair transport variant; full candidate stopped for elaboration cost. |
| `CHECK.sh 09 incremental` | 0 | Final 60-line source; accepted06 content plus explanatory comments. |
| `CHECK.sh 10 fresh` | 0 | Final source, fresh `--safe --no-default-libraries --ignore-interfaces`. |

Statuses143 are intentional SIGTERM, not Agda proof rejection or successful
checking. Processes14362,14570,14708,16889,17567 correspond respectively to
attempts03,04,05,07,08. The last two explicit stops were
`kill -TERM 16889` and `kill -TERM 17567`; earlier stops are preserved by their
recorded exits and timestamps. Full unaccepted candidates survive only as
diagnostic source snapshots, not as public Agda definitions.

The final incremental check ran 11:52:47–11:53:19 UTC (32 seconds), with no
reported warning or unsolved meta. The live source is byte-identical to its
checked immutable snapshot.
The final fresh check ran 11:52:57–11:58:22 UTC (325 seconds), also with no
reported warning or unsolved meta. Both copied source sets contain 98 modules;
these standalone checks compile the target and its dependency closure, not
the independent aggregate of all modules.

`FINAL.sh` checks exits, byte equality of the final source against both checks,
source/log safety scans, and the unchanged earlier lifting hash. `ARCHIVE.sh`
copies and byte-compares all evidence, records pinned toolchain versions, and
checks its complete SHA256 manifest. Commands for the final audits:

```sh
bash docs/direct-r-handoff/verification/combinatory-quotient-laws-2026-10-25/lifting/FINAL.sh > docs/direct-r-handoff/verification/combinatory-quotient-laws-2026-10-25/lifting/final-check.log 2>&1
bash docs/direct-r-handoff/verification/combinatory-quotient-laws-2026-10-25/lifting/ARCHIVE.sh
```

Final source: 60 lines, SHA256
`660b930671b83b5484b046835382be5e209560df11daf4640bf1506784724a43`.
Preserved earlier lifting source SHA256:
`a51dac9210ca9f3def9232cb9360431c17187824761261205f34d27e4f54bf01`.
