# Common normal-model logical substitution

Frozen source: `theories/CombinatoryLogic-rk/agda/NormalizedModelLogical.agda`
(127 lines), SHA256
`4da47729fa1678abbd856e4e373f6e9e70168c6a974e10f951c3615898c28ab1`.
Only this new module and this evidence directory were changed by this task.

## Checked scope

- `U-sub` and `univ-sub`: substitution of type universes and their normal subjects.
- `El-sub-guard`: constructs the substituted decoding guard.
- `El-sub`: decoding naturality for **any** valid target guard.
- `Pi-sub`: dependent-product naturality using the existing native normal lift.
- `subAp`: constructs a valid application certificate after substitution, including
  both hidden ranks and the normalized dependent codomain.
- `app-sub`: subject naturality for **any** valid target application certificate.
- `app-type-sub`: naturality of the full computed ranked result type.

All laws use the unchanged original annotated typing and beta relation. No axiom,
assumed target equation, unsafe pragma, replacement typing judgment or eta rule
was introduced. This is a semantic algebra, not a literal QIIRT recursor or a new
binder-free normalization algorithm. The exact common-interface equation between
native lifting and derived pairing is **not** included: attempts 12–15 were
stopped for elaboration cost. The existing native lifting/comprehension laws
remain checked in their own modules; this adapter remains a separate obligation.

## Commands and environment

`check.sh`, `probe-check.sh`, `verbose-check.sh`, and `trace-check.sh` are the exact
drivers. Every numbered directory contains its immutable module snapshot,
complete copied-source hashes, exact expanded command, UTC start/end times,
exit status and byte-for-byte compiler log. Prefix probes were copied from the
included `probe-*.agda`; no running driver's source was edited.

The pinned compiler is `/tmp/pts-rk-agda-2.8.0.MvVO53/agda`, version
`2.8.0-3d04bac`; Cubical is the pinned checkout recorded in `cubical-commit.txt`.
Every run used a separate source directory, `AGDA_DIR`, and `XDG_DATA_HOME`, with
`--safe --no-default-libraries` and `+RTS -M3G -RTS`. Incremental probes copied
dependency interfaces from `/tmp/pts-rk-combinatory-agda.EWHdAf/source`.
The final fresh run adds `--ignore-interfaces`; its driver invocation is
`bash /tmp/pts-rk-model-logical.VQ49dH/check.sh 16 fresh`.

| Attempt | Invocation | Result |
| --- | --- | --- |
| 01 | `check.sh 01` | Exit 42: missing explicit import of `tt`; repaired. |
| 02 | `check.sh 02` | Exit 143: manually stopped after 60 s to isolate elaboration. |
| 03 | `verbose-check.sh 03` | Exit 143: stopped after 31 s; diagnostic verbosity. |
| 04 | `probe-check.sh 04 incremental universe` | Exit 0: universe prefix, 2 s. |
| 05 | `probe-check.sh 05 incremental el` | Exit 0: universe/decoding prefix, 3 s. |
| 06 | `probe-check.sh 06 incremental pi` | Exit 0: Pi adapter prefix, 57 s. |
| 07 | `check.sh 07` | Exit 143: explicit-rank full attempt stopped after 49 s. |
| 08 | `trace-check.sh 08` | Exit 143: diagnostic full attempt stopped after 201 s. |
| 09 | `check.sh 09` | Exit 143: direct Pi proof with unexpanded Ap fields, stopped after 99 s. |
| 10 | `probe-check.sh 10 incremental app` | Exit 0: U/El plus arbitrary-certificate application laws, 3 s. |
| 11 | `check.sh 11` | Exit 0, 07:02:52–07:03:01 UTC: all eight final laws, 9 s. |
| 12 | `check.sh 12` | Exit 143: exact lift/pair adapter stopped after 142 s. |
| 13 | `check.sh 13` | Exit 143: constructor-pattern lift adapter stopped after 61 s. |
| 14 | `check.sh 14` | Exit 143: arbitrary-guard lift adapter stopped after 66 s. |
| 15 | `check.sh 15` | Exit 143: native-image helper version stopped after 73 s. |
| 16 | `check.sh 16 fresh` | Exit 0, 07:08:46–07:12:44 UTC: fresh safe dependency check, zero warnings. |

Exit 143 here means explicit SIGTERM during a diagnostic; it is not a compiler
proof rejection. The successful optimization was a direct normal-image Pi proof
and pattern matching `Ap` to its domain/codomain pair before constructing the
substituted certificate. The frozen source is byte-identical to attempt 11.
Final source/snapshot comparison also passed after the fresh check. The final
log contains no warning, error, or unsolved-goal diagnostic.

`archive.sh` copies completed attempts only, without source trees or interface
caches. `archive.sha256` and `archive-check.log` certify all archived payloads.
