# Contextual decoding diagnostics: no accepted decoding extension

These four root-worker candidates are archived diagnostic evidence only.
Attempt 01 checks a helper-only refactor of the existing universe graph and
guard; it adds **no** source `El-univ` equation. The three full contextual
`El-univ` extensions, attempts 02–04, exhaust the configured heap. None of
these candidate files is promoted into the live formalization by this ledger.

| Attempt | UTC start–finish, 2026-10-25 | Seconds | Actual exit | Outcome |
| --- | --- | --- | --- | --- |
| 01 | 15:09:02–15:09:41 | 39 | 0 | Helper-only factoring: `universe-witness-path`, `native-univ-graph`, `native-univ-guard`; no new decoding source path. |
| 02 | 15:11:00–15:12:31 | 91 | 251 | Full contextual `El-univ` candidate using the existing native decoding equation; heap exhausted. |
| 03 | 15:13:43–15:15:17 | 94 | 251 | Full candidate with direct normal-form equality proof by `nf-path ... refl`; heap exhausted. |
| 04 | 15:17:43–15:19:14 | 91 | 251 | Full candidate with opaque universe-witness proof; heap exhausted. |

All three rejected logs explicitly report `Heap exhausted` and a maximum
heap of 3,221,225,472 bytes (3 GiB). These are resource failures, not successful
kernel checks, timeouts, or proofs that contextual decoding is impossible.
The ordinary logs do not locate the expensive declaration. Attempt 01's
success does not establish the missing source-path interpretation or its
coherence.

## Exact checks and snapshots

The unchanged root driver is `CHECK.sh`, SHA256
`06ac76983a0ff5905fadb2a1fc98ff4078e63a34f1632b4909549c18e224c648`.
All four attempt-local `driver.sh` copies match it byte-for-byte.

```sh
bash docs/direct-r-handoff/verification/combinatory-contextual-actions-2026-10-25/decoding/CHECK.sh 01
bash docs/direct-r-handoff/verification/combinatory-contextual-actions-2026-10-25/decoding/CHECK.sh 02
bash docs/direct-r-handoff/verification/combinatory-contextual-actions-2026-10-25/decoding/CHECK.sh 03
bash docs/direct-r-handoff/verification/combinatory-contextual-actions-2026-10-25/decoding/CHECK.sh 04
```

The compiler is `/tmp/pts-rk-agda-2.8.0.MvVO53/agda`, version
`2.8.0-3d04bac`, with Cubical commit
`b150186d2544e7efeddd31e5d14a8b9ecbb100f7`. All checks use
`--safe --no-default-libraries`, isolated configuration/data directories,
explicit source/library paths, and `+RTS -M3G -RTS`. They are incremental
checks using final-106 interfaces from
`/tmp/pts-rk-combinatory-agda.p4q5Sw/source`, not fresh closure acceptance.

Each numbered directory contains its exact frozen candidate, immutable driver,
expanded command, copied-source manifest, full log, actual exit, and UTC
timestamps. `ARCHIVE.sh` compares every archived payload to the scratch
original, verifies every copied dependency against its original manifest,
and compares each candidate to the checked source. It includes no interfaces,
compiler cache, or live proof edit.

| Attempt | Candidate lines | SHA256 |
| --- | --- | --- |
| 01 | 361 | `13ea8a411f984a3228e6a5966fde986a68055d148400a565a8f9940409454635` |
| 02 | 400 | `6ad03e0346c1db982421a5a92afbb2926693c8475d7acc7fe2fa3373c90e4f8a` |
| 03 | 401 | `5ca870881875c0a06db17078004de59b4574a1ec5189c7b0bc39cbce42143c6f` |
| 04 | 402 | `176c6238ecbda6430e21716c35458c7987cfc290d2171b80e07bb08cf58562b1` |

The original scratch root is `/tmp/pts-rk-contextual-decoding.JhB1ve`.
Further localization, any accepted source-path proof, and full aggregate
verification belong to separate checks. No rejected source here is a theorem.
