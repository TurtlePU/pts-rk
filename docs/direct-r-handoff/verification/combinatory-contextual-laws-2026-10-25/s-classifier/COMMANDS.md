# Normal applications and the remaining S-classifier specialization

This ledger accepts only `NormalizedModelNormalApplication.agda` (70 lines).
The concrete dependent S-classifier remains open. The archived interface and
telescope experiments are not active formalization modules or new theorems
about that classifier.

## Accepted result and boundary

For independent common-model inputs `Γ`, `D`, `E`, `f`, and `x`, ordinary
function/argument classifier guards, and a proof that the raw application
`app (body f) (body x)` is already normal, `AtInputs` provides:

- `value`, constructed from original `NativeTyping.application` and the supplied
  raw normality proof;
- `code`, its literal raw application code;
- `agrees`, equality with the actual `App.app-guarded` operation;
- `classifier`, its exact full ranked classifier, substituted along the actual
  identity/argument pair.

`AtUniverse` specializes the codomain to a universe, derives `at-universe`, and
provides `family`, `family-code`, and `family-agrees`. The last theorem compares
the stored family to the literal `El` of the actual guarded application, using
the independently derived ordinary universe guard. Neither the requested
result classifier nor the family equality is an input premise. The proof uses
original typing, established normalization/uniqueness, and raw normality; it
adds no typing rule, postulate, eta conversion, or unsafe pragma.

This is a reusable sharing lemma for already-normal applications, not a new
general normalization algorithm or a completed source-QIIRT interpretation.
In particular, specializing it at the concrete first S-family telescope still
exceeded the incremental resource limit. The existing independently derived
`NormalizedModelClassifierCodes.Template.first-guard` is unchanged. No later
concrete S-stage theorem was accepted in this ledger.

## Immutable checks

All checks use Agda `2.8.0-3d04bac` at
`/tmp/pts-rk-agda-2.8.0.MvVO53/agda`, Cubical commit
`b150186d2544e7efeddd31e5d14a8b9ecbb100f7`, and isolated configuration/data
directories. The incremental cache is the preceding fresh-105 snapshot at
`/tmp/pts-rk-combinatory-agda.PiJi5I/source`. Each attempt copied the live Agda
sources before invocation, archived the exact owned sources and target,
recorded the complete copied-source hash manifest and expanded compiler
command, and recorded actual UTC start/end times, log, and exit status.
`CHECK.sh` was frozen before attempt 01 and was not edited while any driver ran;
its SHA256 is
`0309145b2400c4763c15d98e631f8f98d4bd0b01878d3ad9869b7c56e243f138`.

From the repository root, each command below uses the same prefix:

```sh
bash docs/direct-r-handoff/verification/combinatory-contextual-laws-2026-10-25/s-classifier/CHECK.sh
```

| Attempt | Arguments after the prefix | UTC start–end, 2026-10-25 | Actual exit | Scope |
| --- | --- | --- | --- | --- |
| 01 | `01 NormalizedModelNormalApplication incremental` | 14:29:53–14:30:05 | 0 | Final 70-line independent application/family package. |
| 02 | `02 NormalizedModelSClassifier incremental` | 14:30:48–14:32:19 | 124 | Concrete first S-family specialization of the opaque application package; 90-second timeout, not accepted. |
| 03 | `03 NormalizedModelSClassifier incremental` | 14:40:24–14:41:54 | 124 | Three-operation semantic interface, native instance, and generic first-family telescope; 90-second timeout, not accepted. |
| 04 | `04 NormalizedModelSClassifier incremental /tmp/pts-rk-s-neutral.rNilb0/interface-prefix.agda` | 14:43:30–14:43:51 | 0 | Only the 61-line operation record and native instance; no telescope theorem. Archived as a probe, not retained in active sources. |
| 05 | `05 NormalizedModelNormalApplication fresh` | 14:44:21–14:48:55 | 0 | Fresh safe check of the frozen accepted helper: 274 seconds, 42 project modules, zero warnings. |

Incremental checks use `/usr/local/bin/timeout 90`; exit 124 records a real
resource cutoff, not a compiler rejection or proof of impossibility. Fresh
acceptance uses `--safe --no-default-libraries --ignore-interfaces` and no
timeout. All checks have a 3 GiB RTS heap ceiling. The exact commands are in
the numbered `command.txt` files.

The full 112-line failed interface/telescope candidate is additionally saved
as `UNVERIFIED-operations-telescope.agda`. Attempt 02 preserves the earlier
44-line candidate. Attempt 04's snapshot is the exact 61-line checked prefix,
not the whole unverified candidate. No `NormalizedModelSClassifier.agda`
remains in the active source directory.

## Archival and next obligation

The final source SHA256 is
`808330c1db10ee68463d3ac50f6ac4298c8c67966a41058802e38d62e88970c7`.
The archival command `ARCHIVE.sh 05` copies and compares every attempt payload,
checks every copied dependency source against its original manifest, compares
the final snapshot with the live frozen source, and hashes the evidence
payload. Parent integration separately checks the complete aggregate.

The next proof obligation is still the complete literal dependent S
classifier, including paired-lift transports and all its dependent families.
The present probes localize the obstacle to elaboration of concrete telescope
input types: making only the application result opaque, or abstracting only
term producers, did not complete that specialization within the bounded
checks. This is a resource observation, not a mathematical obstruction.
