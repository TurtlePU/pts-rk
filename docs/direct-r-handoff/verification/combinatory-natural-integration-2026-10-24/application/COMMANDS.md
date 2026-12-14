# QIIRT application-naturality guard — 24 October 2026

New source: `theories/CombinatoryLogic-rk/agda/CombinatoryApplication.agda`.
The original Combinatory, SCoherence, SCanonical and SGuardIrrelevance
sources were not edited. No repository aggregate or documentation was edited
by this worker. Registration and aggregate verification belong to the parent.

The final module proves `lift-pair`, `single-natural`, a canonical `mapAp`
certificate for every application/substitution, its `mapAp-type` guard,
unconditional `app-natural`, exact computed output typing, and term/type
identity/composition equations. All facts follow from existing constructors
and equations. No postulates, holes or disabled checks are added.

Scope: this discharges application naturality for the canonical reindexed
certificate. It does not prove uniqueness of arbitrary application
certificates, eliminate all logical beta-S/K/P endpoint guards, interpret
the QIIRT in original syntax, or prove dependent combinatory completeness.

The initial task's Template guard obligation was already proved by
SCanonical and SGuardIrrelevance. Attempts 01 and 02 independently duplicated
those proofs; their sources were discarded from the active development and
retained only here as diagnostics. They are not counted as new progress.

## Toolchain and exact checking

Scratch: `/tmp/pts-rk-combinatory-guards.QJnWBb`.
Every attempt copies its source into a separate directory, isolates
`AGDA_DIR` and `XDG_DATA_HOME`, and uses the pinned Agda 2.8.0-3d04bac and
Cubical commit b150186d2544e7efeddd31e5d14a8b9ecbb100f7.
Each command uses `--safe --no-default-libraries --ignore-interfaces`
and a 2 GiB heap cap; Cubical mode is specified by source pragmas.
Expanded commands, versions, hashes and raw checker logs are retained per
attempt. No interfaces, caches or compiler data directories are archived.

| Attempt | UTC start–end | Exit | Result |
| --- | --- | --- | --- |
| 01 | 05:38:02–05:38:23 | 0 | Redundant Template construction draft. |
| 02 | 05:39:12–05:39:34 | 0 | Redundant draft plus guard irrelevance. |
| 03 | 05:41:07–05:41:29 | 42 | New application proof: local `a` clashes with generalized variable. |
| 04 | 05:41:47–05:42:08 | 0 | Corrected core application-naturality proof. |
| 05-final | 05:42:15–not recorded | driver 2 | Driver modified during the pending run; invalid completion evidence. |
| 06-final | 05:42:29–05:42:50 | 0 | Complete renamed final source, zero warnings. |

Attempt 05's shell reported an unexpected EOF while looking for a matching
quote and a syntax error at end of file (tool session 82182). The checker
log contains no source error, but no compiler exit code/end timestamp was
recorded. It is NOT treated as a successful proof check. Attempt 06 uses
an independent source/config/data directory and completed normally with the
final driver unchanged during that run. The archived driver is its final
version; per-attempt expanded command files are authoritative for earlier
module names. Attempts 01–04 and 06 have numeric compiler status files.

Final repeat command (creates a new attempt directory):

```sh
bash /tmp/pts-rk-combinatory-guards.QJnWBb/CHECK.sh 07-repeat
```

The 106-line final source contains 12 public definitions/proofs. Its
application excerpt is delimited by `BEGINAPPLICATIONGUARDS` and
`ENDAPPLICATIONGUARDS`.

## Logical-equation review

The existing beta-S/K/P constructors have fixed heads and saturation
arities, actual application certificates, and explicit output-type guards.
There is no new eta equation, arbitrary reduction oracle or newly assumed
native soundness. Their intended native expansions support the displayed
computation equations, but this source is not a native interpretation proof.
In particular, deriving guard paths for arbitrary alternate `Ap`
decompositions would require more than canonical substitution naturality;
product injectivity/certificate coherence remains a separate obligation.
