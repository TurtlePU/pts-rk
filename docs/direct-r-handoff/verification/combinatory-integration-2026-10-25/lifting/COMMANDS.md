# Exact literal lifting and product naturality

Scope: new `NormalizedModelLiftLaw.agda` and this evidence directory only.
The worker did not edit any preceding source, note, aggregate, shared handoff,
or previous evidence archive. No commit, index-writing operation, or push.

## Checked result

`Lift.lift-as-pair` has the explicit conclusion
`C.lift σ A ≡ derived p`, for every valid ranked guard `p`, where `derived`
uses the literal `fstS id` weakening, composition, last variable and ordinary
guarded pairing. `Lift.Pi-sub-pair` proves the product-substitution equation
with that same literal pairing. `native-is-lift` is proved by `refl`.

The proof establishes raw variable-image equations directly at the common
model interface. Normal uniqueness gives the composition images; substitution
extensionality gives the lift equation; native beta and normal uniqueness give
product naturality. `AtTarget` keeps the target declaration independent during
these proofs. `Lift` then supplies the actual normalized declaration and the
already proved `pullTy-sound` witness. No target equation, axiom, normalization
termination premise, or disabled check is introduced.

The optional named construction of a canonical pairing guard did not complete
within its time limit and is not exported. The accepted equations hold for
every supplied valid guard; they do not claim a new literal-QIIRT recursor or
complete source interpretation.

Final source: 96 lines, SHA256
`d5b669a5e217270c0bf87c5ecbbff171bc6346cb4cf9484b7b392af7ac18fc8c`.
It is byte-identical to accepted attempt12 after the optional attempt13 was
removed. Attempt12 passed 12:33:45–12:33:50 UTC, exit0, no warnings or metas.
Final fresh attempt14 passed 12:36:48–12:40:19 UTC (211 seconds), exit0,
with no warnings or unresolved metas. The final source audit also passes:
both accepted snapshots match the live file and all97 prior proof bodies are
unchanged.

## Exact verification commands

All driver invocations ran from `/Users/akuklev/air/pts-rk`. In the table,
`CHECK.sh` and `TRACE.sh` abbreviate the full repository-relative prefix
`docs/direct-r-handoff/verification/combinatory-integration-2026-10-25/lifting/`.
Every invocation used `bash` followed by that full driver path and the listed
arguments. Both immutable drivers are included here.

Each attempt first copies all live Agda sources into a distinct scratch tree,
then records their hashes. Optional prefix probes truncate only the private
copied target. Incremental runs copy the preceding fresh98 interfaces from
`/tmp/pts-rk-combinatory-agda.LXHMZd/source`. Fresh checking ignores interfaces.
Separate `AGDA_DIR` and `XDG_DATA_HOME` directories isolate generated data.
All checks use pinned Agda2.8.0-3d04bac, the pinned Cubical checkout,
`--safe --no-default-libraries`, and a3GiB heap limit. The exact expanded
argument vector, target snapshot, full log, source manifest, UTC times and exit
are archived per attempt. Sources/copies were never edited during a check.

Incremental commands additionally run under `/usr/bin/perl -e
'alarm 90; exec @ARGV' --`, so a slow probe receives SIGALRM after90seconds.
Exit142 is this resource stop, not an Agda proof rejection or a passed check.

| Invocation | Exit | Result |
| --- | --- | --- |
| `CHECK.sh 01 incremental` | 0 | Independent native literal-image lemma. |
| `CHECK.sh 02 incremental` | 142 | Direct concrete-context image proof;90s stop. |
| `CHECK.sh 03 incremental` | 142 | Independent native lift/pair theorem specialized through native typed records;90s stop. |
| `CHECK.sh 04 incremental 72` | 0 | Native lift/pair prefix; Cubical indexed-match warning. |
| `CHECK.sh 05 incremental 91` | 0 | Through literal model Guard/derived definitions; same warning. |
| `CHECK.sh 06 incremental` | 142 | Independent model target; native record-equality specialization still costly. Indexed matches replaced by `fin-cases`. |
| `TRACE.sh 07` | 142 | Same candidate with `-v tc.decl:10`; no extra declaration trace emitted;90s stop. |
| `CHECK.sh 08 incremental` | 142 | Model image proof using specialized native image equality;90s stop. |
| `CHECK.sh 09 incremental` | 0 | Direct MODEL-level image normal uniqueness; full lift/pair law,3seconds. |
| `CHECK.sh 10 incremental` | 42 | Product proof: `beta-pi` imported from wrong module; repaired. |
| `CHECK.sh 11 incremental` | 0 | Full lift and product laws,5seconds; no warnings. |
| `CHECK.sh 12 incremental` | 0 | Compact96-line module; explicit public native-lift conclusion and `refl` adapter,5seconds; no warnings. |
| `CHECK.sh 13 incremental` | 142 | Optional canonical guard construction;90s stop, removed from live source. |
| `CHECK.sh 14 fresh` | 0 | Final source and fresh dependency closure, `--ignore-interfaces`; no warnings or unresolved metas. |

Warnings and unsuccessful candidates remain in the diagnostic snapshots only;
the final source has no unsupported indexed matches or unaccepted definitions.
The standalone fresh copied tree has101 modules; its check compiles the target
and transitive dependencies, not the independent all-module aggregate.

Final evidence audit commands:

```sh
bash docs/direct-r-handoff/verification/combinatory-integration-2026-10-25/lifting/FINAL.sh > docs/direct-r-handoff/verification/combinatory-integration-2026-10-25/lifting/final-check.log 2>&1
bash docs/direct-r-handoff/verification/combinatory-integration-2026-10-25/lifting/ARCHIVE.sh
```

`FINAL.sh` checks source equality against both accepted copies, safety/log
scans, and preservation of the97 preceding proof bodies. `Everything.agda`
is excluded from that preservation comparison because the coordinating worker
updates its aggregate imports. `ARCHIVE.sh` byte-compares all copied evidence
and validates the archive SHA256 manifest. No generated interface or unrelated
source tree is committed with this compact archive.
