# Literal K/P classifier comparison

NormalizedModelAtomTypes.agda: 103 lines, frozen SHA-256
421c1e5a35b885902966e2cc8df3a70c77b74ac632d9f1e157bf496779eb7e06.
For every normal context and numerical instance, the literal K/P classifier
expressions equal the declared native atom types. Weakening is literally
fstS id; code equality follows from normal uniqueness and native substitution.
The same atom inhabits the literal rank-and-type fibre by transport.
No source-QIIRT recursor or S classifier comparison is claimed.

Run from the repository root:

```sh
bash docs/direct-r-handoff/verification/combinatory-quotient-laws-2026-10-25/classifiers/CHECK.sh attempt01
bash docs/direct-r-handoff/verification/combinatory-quotient-laws-2026-10-25/classifiers/CHECK.sh attempt02
bash docs/direct-r-handoff/verification/combinatory-quotient-laws-2026-10-25/classifiers/CHECK.sh attempt03
bash docs/direct-r-handoff/verification/combinatory-quotient-laws-2026-10-25/classifiers/CHECK.sh attempt04 fresh
```

Each directory contains the exact expanded command, copied source snapshot,
source manifest, start/end timestamps, raw log and numeric exit status.
Attempts 01/02 exited 42: respectively unsolved dependent-congruence metas,
and an explicit congruence codomain given as a Set instead of a family.
Attempt03 passes after explicitly specifying the constant codomain family.
Final attempt04 passes fresh with --safe --no-default-libraries
--ignore-interfaces, isolated configuration/data and pinned Agda/Cubical.
The final source is identical in attempts03/04; no warnings or proof escapes.
Read-only independent review found no hidden target premise or overclaim.
