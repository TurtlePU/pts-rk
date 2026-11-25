# Normal-model classifier code laws

Frozen final source: `theories/CombinatoryLogic-rk/agda/NormalizedModelClassifierCodes.agda`,
176 lines, SHA256
`ee2812bc1909d4cba83384ff40af457dc82c2b16ade4fdf2d32baf9005664702`.
Only this new module and this evidence directory were changed by this worker.
No preceding source body, Everything, paper, shared handoff, Git index, commit
or push was changed by this worker. Root handles combined integration.

## Checked scope and explicit boundary

`q-type-code` and `weaken-type-code` calculate the stored code of the actual
computed classifier of the newest variable and of a weakened term.
`ty-rename-code` identifies normal type substitution with a renaming whenever
the substitution's original variable images are that renaming.
`lift-wk-code` specializes this to common-model lifted weakening.
`lift-pair-wk-code` proves the same equation for the **literal derived pair**
for every ordinary valid structural guard, using the previously checked
`NormalizedModelLiftLaw.Lift.lift-as-pair`. No desired classifier equation is
assumed. `return-q-code` handles the literal identity/newest-variable pair.

`app-code` identifies actual normalized guarded application with the application
of its supplied original codes whenever that application is already normal.
Its premises are the ordinary typing guards, codes of the two inputs, and
normality of their raw application, not a requested output typing/equality.
`appUType` derives the universe result guard of a universe-valued application.

`Template` constructs the literal initial declarations of the dependent S
telescope in every ambient context and at arbitrary ranks. `first-guard`
**derives** its first ordinary annotation guard `BGuard` from computed-type code
laws and original ranked-code injectivity. It is not a new guard premise.

The full seven-guard dependent S classifier agreement remains open. The
unaccepted 380-line candidate is retained as
`UNVERIFIED-native-lift-template.agda`; it is not imported or claimed checked.
Its lifting expressions use the common native lift, so even acceptance of
that candidate would still need the dependent comparison with literal paired
lifts, or a version taking each ordinary structural pairing guard explicitly.
The new `lift-pair-wk-code` provides that literal code-level bridge but does
not silently claim the entire dependent transport.

The compiler resource blocker is isolated before the first decoded family:
base declarations and code laws check, but adding the concrete first
`app-guarded ... (q A₁) pB (qGuard A₁)` did not complete within 120 seconds.
Abstract decoded families, opaque guards, explicit ranks, sibling-module
opaque weakened terms, and an independent-domain apply-to-newest helper did
not resolve that sampled elaboration. These timeouts are not mathematical
counterexamples or compiler type errors. There is no full source-QIIRT
recursor, complete S classifier, source adequacy or internal consistency
claim in the accepted module.

## Commands and retained attempts

Pinned compiler: Agda 2.8.0-3d04bac. Cubical commit:
`b150186d2544e7efeddd31e5d14a8b9ecbb100f7`.
Each driver invocation copies all source files into its own directory below
`/tmp/pts-rk-s-classifier.7RLOPe`, writes hashes of the immutable copied source,
and records the expanded command, UTC start/end, actual exit status and full
output. Incremental checks use prior101 dependency interfaces from
`/tmp/pts-rk-combinatory-agda.fwZHwv/source`. Configuration and data directories
are isolated. Every compiler command uses `--safe --no-default-libraries` and
`+RTS -M3G -RTS`. Incremental checks have an explicit 120-second timeout;
fresh checks additionally use `--ignore-interfaces` and have no timeout.

Attempts01–19 used the old candidate module name `NormalizedModelSClassifier`.
`CHECK-initial.sh` preserves that driver. Its optional third-argument prefix
override was added between completed attempts01 and02; earlier invocations
have identical expanded commands. Prefix files were edited only between
copies; each exact checked prefix is retained as `snapshot.agda`.
The live module was renamed after18, while copied fresh19 source remained unchanged.
Final `CHECK.sh` checks `NormalizedModelClassifierCodes`; the only source change
between18/19 and20 is the module-name line. The renamed module is checked
fresh independently in20.

All dates below are25 October2026 UTC. Each invocation starts with
`bash CHECK.sh` (the pre-rename driver for01–19). `prefix` means the third
argument named beneath the table; the retained command and snapshot are
authoritative.

| Attempt | Invocation suffix | UTC start–end | Exit and scope |
| --- | --- | --- | --- |
| 01 | `01 incremental` | 13:17:33–13:19:33 | 124; initial full helpers. |
| 02 | `02 incremental prefix` | 13:20:26–13:22:26 | 124; old lifted guard and pair prefix. |
| 03 | `03 incremental prefix` | 13:23:24–13:23:26 | 0; newest-variable guard only. |
| 04 | `04 incremental` | 13:26:03–13:28:03 | 124; direct sndType/composition lift guard. |
| 05 | `05 incremental prefix` | 13:27:00–13:29:00 | 124; isolated direct lift guard. |
| 06 | `06 incremental` | 13:27:59–13:28:11 | 0; code helpers with common native lift. |
| 07 | `07 incremental` | 13:30:03–13:32:03 | 124; full native-lift template candidate. |
| 08 | `08 incremental prefix08` | 13:31:08–13:31:20 | 0; initial template declarations and codes. |
| 09 | `09 incremental prefix09` | 13:32:04–13:34:04 | 124; first dependent template stage. |
| 10 | `10 incremental prefix10` | 13:33:31–13:35:31 | 124; abstract first application/family. |
| 11 | `11 incremental prefix11` | 13:34:23–13:36:23 | 124; first application alone. |
| 12 | `12 incremental prefix12` | 13:35:58–13:37:58 | 124; opaque variable guard. |
| 13 | `13 incremental prefix13` | 13:36:27–13:38:27 | 124; explicit ranks. |
| 14 | `14 incremental prefix14` | 13:37:06–13:39:06 | 124; abstract weakened head. |
| 15 | `15 incremental prefix15` | 13:37:51–13:39:51 | 124; sibling-module opaque head. |
| 16 | `16 incremental prefix16` | 13:39:02–13:41:03 | 124; independent-domain apply-to-newest helper. |
| 17 | `17 incremental` | 13:41:20–13:41:38 | 0; accepted helpers and derived first annotation guard. |
| 18 | `18 incremental` | 13:42:30–13:42:47 | 0; literal arbitrary-guard lifted-pair code added. |
| 19 | `19 fresh` | 13:42:54–before13:48:26 | Wrapper exit2; compiler status/end unrecorded. Not acceptance. |
| 20 | `20 fresh` | 13:43:44–13:47:58 | 0; renamed final source, fresh safe acceptance, zero warnings. |

Prefix paths are `/tmp/pts-rk-s-classifier.7RLOPe/prefix.agda` for02/03/05 and
`/tmp/pts-rk-s-classifier.7RLOPe/prefixNN.agda` for08–16. Exit124 is the explicit
timeout's actual status, not acceptance. A preliminary attempt to prepare08
with two patch operations targeting one prefix was rejected by apply_patch;
it changed no file and ran no compiler. The subsequently prepared prefix08
and every compiler invocation are retained exactly.

Attempt19 has a bookkeeping failure: the live driver was edited for the new
module name while its shell was waiting for the old compiler command. When
the shell resumed, its file offset encountered changed text and reported an
EOF/quote parse error, exiting2 before recording the compiler status/end.
The source snapshot and compiler log were unchanged, and an interface was
emitted, but the compiler exit is **unknown**, not inferred from that artifact.
The exact observed shell error/status and the observation-time bound are
retained separately; no fabricated compiler exit or exact end timestamp is
supplied. Attempt20 started after the driver edit and independently completed
with a recorded fresh safe exit0 in254 seconds. Only20 is final acceptance.

The final archival command is `bash ARCHIVE.sh 20`. It compares every archived
payload with its immutable original, checks every entire copied-source
manifest after compilation, records the pinned versions and final source
hash, compares final snapshot with live source, and hashes/checks the archive.
Copied dependency trees and compiled interfaces are not added to Git.
No new Rocq/MM0/full-repository CI or Print Assumptions run is claimed here.
