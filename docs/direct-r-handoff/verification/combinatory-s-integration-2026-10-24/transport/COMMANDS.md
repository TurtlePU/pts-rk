# Literal QIIRT transport — 24 October 2026

All attempts use the immutable CHECK.sh, copied live Agda sources, isolated
configuration/data and pinned Agda 2.8.0-3d04bac/Cubical v0.9. The driver
records the expanded command, source hashes, source snapshot, UTC timestamps,
exact output and exit code. Incremental attempts copy the preceding checked
87-module interfaces; fresh attempts use --ignore-interfaces. All use --safe
--no-default-libraries and a 3 GiB heap limit. No earlier proof body is edited.

From the repository root:

```sh
bash docs/direct-r-handoff/verification/combinatory-s-integration-2026-10-24/transport/CHECK.sh 01 incremental
```

Repeat with the attempt number and mode in the table. Each number names a
new immutable scratch directory under /tmp/pts-rk-combinatory-transport.P5BZQr.

| Attempt | Mode | Exit | Scope |
| --- | --- | --- | --- |
| 01 | incremental | 42 | Annotation Sigma-path elaboration ambiguity. |
| 02 | incremental | 0 | Explicit Parameters path; certificate and application congruence. |
| 03 | fresh | 0 | Adds universe-valued application and decoding naturality. |
| 04 | incremental | 0 | Adds endpoint transport by equality elimination. |
| 05 | fresh | 0 | Same endpoint-transport version. |
| 06 | incremental | 0 | Adds certificate retargeting and finite spine reindexing. |
| 07 | fresh | 0 | Final 143-line source, 07:02:36–07:02:58 UTC. |

The first failure is repaired by specifying PathP's constant Parameters
family, not by adding an axiom. Congruence compares supplied annotation
paths; arbitrary source application-certificate uniqueness is not assumed.
Universe-valued applications use the literal app-sub result guard derived
from U-sub. mapSpine derives all intermediate guards. The preceding full
checkpoint's hash verification passed before any documentation/import edits.
