# Guarded head comparison — 24 October 2026

Preparation only. No fresh proof compilation, registration edit, index mutation,
commit, push or cleanup is performed here. Previous frozen proofs, workers and
verification records remain untouched. Root owns the new proof/registration
scope and will explicitly authorize its final freeze.

## Preservation baseline

```sh
bash docs/direct-r-handoff/verification/self-consistency-guarded-head-comparison-2026-10-24/CAPTURE.sh
```

PASS 12:15:12–12:15:28 UTC, exit 0, all 34 stages, before any new proof edits.
HEAD is `0b1bba84aad6d1bb63383223a3fd94121342c626`. All 678 existing
source/configuration/reference inputs are hashed and byte-archived, including
all 95 tracked frozen-ZFC files and their documentation; the complete directory
matches `ffa7131`. Original self-consistency Dune/Audit and combinatory Dune are
separately snapshotted. The one-shot driver refuses to overwrite its baseline.

All 14,105 semantic index entries, full entry flags and cached binary diff are
stable during capture. Full status (7,137 entries), raw/stat/numstat diffs,
versions, package list, disk observation, source archive/hash, exact commands,
times and exit statuses are retained under `baseline`, not dumped to chat.
Existing changes are neither staged nor reset.

Toolchain: Rocq 9.2.0, OCaml 4.14.2, Dune 3.23.1, Stdlib 9.1.0,
Equations 1.3.2+9.2. Existing Agda/Cubical versions are recorded only as context;
no new Rocq or Agda verification is implied by version capture.

## Fixture and fail-closed driver preparation

```sh
bash docs/direct-r-handoff/verification/self-consistency-guarded-head-comparison-2026-10-24/VERIFY-BASELINE.sh
bash docs/direct-r-handoff/verification/self-consistency-guarded-head-comparison-2026-10-24/PREPARE-SCOPE.sh
```

Fixture preparation PASS 12:16:54–12:16:59 UTC, all 28 expected-status stages:
all 27 inherited gate regressions, protected-baseline refusal, malformed
inventory rejection, exact source fixture, whole frozen-ZFC and original-kernel
comparisons, private-index mapping and live/private semantic-entry/full-flag
preservation. The cached diff and all preparation drivers remain unchanged.
This is a source-fixture test, not a proof build or recursive kernel audit.

Scope preparation PASS 12:17:16 UTC, all eight expected-status stages,
record `scope-preparation.5TUEBY`. All unfrozen launchers and direct runner
correctly refuse execution with exit 2. Authored script whitespace and all
driver hashes pass; captured raw logs are never whitespace-reformatted.

## Proposed, unfrozen scope

The initial scaffold proposed three modules. Root subsequently expanded
`SCOPE.sh` to `HeadContinuation`, `GuardedComparisonTrace`,
`GuardedComparisonRealization`, `GuardedComparisonAgreement`,
`GuardedHeadComparison` and `GuardedComparisonObservations`, aggregate
`GuardedHeadComparisonAudit`, alias `guarded-head-comparison-audit`.
Root may revise this scope before freezing. Four reported worker roots are
listed in `WORKERS.sh`; neither final source scope nor archival is frozen yet.

The new drivers retain the preceding strict checks: complete public Check/Print
coverage including proof-mode Definitions/Fixpoints; precisely additive
registration; all prior-body hashes; exact source-only isolation; fresh
absolute dependency compilation; complete recursive VM-enabled kernel replay;
fresh pristine full raw inventory equality; all original-kernel/frozen-ZFC
comparisons; exact source/driver/worker/log copies and final live preservation.
Full frozen-ZFC checks run before expensive proof work as well as afterward.

Index checks preserve baseline and pre-run semantic entries/full flags and
cached diffs, recording additions separately. Raw private-index checksums are
observations, not equality gates. Only the explicitly frozen new sources and
precisely additive Dune/Audit metadata may overlay the captured baseline.
Independent live Agda changes, if any, are observed without claiming a new
Agda verification. The final fresh audit remains unlaunched until root's
explicit successful-source freeze and authorization.

## Six-module source review (pre-freeze)

Read-only inspection covers all six current module bodies. Frozen owner hashes
for HeadContinuation (14 endpoints), GuardedComparisonTrace (5) and
GuardedComparisonAgreement (9) match their reports. The other modules remain
in progress: current declaration extraction gives 15 realization, 36 negative
fold, and 12 observation endpoints, hence 91 provisionally. These counts are
not a final compilation or coverage claim; extraction must repeat after freeze.

The companion trace adds only independent one-layer views at atom leaves.
Its standard compiler recurses on raw shapes, retains literal Zip/symbolic
outputs, and includes all raw pairs rather than filtering accepted inputs.
The negative fold uses the left induction hypothesis and carries the right
Boolean as an opaque suffix. Its laws concern beta conversion under Holds,
not arbitrary Boolean canonicity or eta. Head hypotheses belong to the
consumer, not trace admission. Agreement uses the exact rank-three Same
motive instead of attempting to eliminate into the rank-six bare Trace.
Expected-type checker helpers conclude original Typed, preserve annotations,
and require separately proved expected-type formation. No new rule or
replacement target judgment was found. Whole-checker source provenance,
right-branch extraction, the negative All-package and uniform internal
soundness remain outside this local result.

The independent preservation check finds all 676 captured non-registration
inputs byte-unchanged. No old proof/configuration body is edited by this
continuation. `NOTE.sh` is prepared under the new evidence tag and syntax
checked; it has not been run. It preserves the previous all-page inspection
and exact source/PDF/log/text archival, without image or TeX caches.

Expanded-scope preparation PASS 12:30:45 UTC, all eight expected-status stages
and all 27 inherited regression tests, record `scope-preparation.71gbum`.
All launchers still correctly refuse the unfrozen scope; no proof build runs.

Root authorized the new aggregate after adding the registrations. The
provisional aggregate has exactly 91 Check/Print pairs in module order
14 + 5 + 15 + 9 + 36 + 12. The declaration-coverage and precisely additive
registration gates pass against the captured baseline. Its final line has
one terminating newline and no blank EOF line. The no-index whitespace
check reports no diagnostics (exit 1 denotes the new-file difference).
This is not a final freeze: observation endpoints may still grow, and the
aggregate will be regenerated and checked against the final owner sources.

The observations owner subsequently added `standard_head_refuter_typed`.
The provisional aggregate now has 92 exact Check/Print pairs, with 13
observation endpoints; the declaration gate passes again. Its full module
and the negative consumer are still awaiting their final successful builds.
Root then added the structurally proved `trace_after_three` lookup helper;
the aggregate's exact provisional coverage is now 93, with 37 negative-fold
endpoints. This is still a pre-freeze declaration check, not a build result.

The observations owner reports attempt02 as INVALID evidence: its active
driver was edited, the compiler was deliberately interrupted, and the
resumed shell truncated the log and wrote exit 0 without completing the
module. That recorded zero is not a successful proof result. The remaining
raw files and the owner's correction/selected tool excerpts must be retained
as-is; selected excerpts are not an intact original log. Final successful
worker compilation and the independent immutable fresh audit are still
required. No fresh audit has launched, and its per-invocation read-only
drivers will not be edited while running.

A pre-archive format inspection found the realization worker's retained
whitespace-only `.diff` evidence. The new archival driver includes that
extension byte-exactly and remains syntax-checked; `.vo` and `.glob` compiled
caches are excluded. No previous driver or evidence snapshot was changed.

## Documentation verification

Root ran the new `NOTE.sh`: build PASS 12:40:45–12:40:51 UTC,
all-page inspection PASS 12:40:51, both exit 0. The exact source/PDF/log
archive `note.H3eg25` reports result 0 and archive exit 0. It retains 14
nonempty pages, six links, required text/mathematics and all-page rendering.
Root visually reviewed pages 8, 9, 10 and 14; formulas fit their margins.
The note worker is `/tmp/pts-rk-guarded-head-comparison-note.nHjWAO`, with
TeX build `/tmp/pts-rk-consistency-note.ve22F0`. The source SHA256 is
`b668fc23d5a80abde92884daf60072aa6908d3d1b1d5b68eef4d0c0b169adc4e`;
the PDF SHA256 is
`71b0c000e4b5d6754c0369dc2bd6dc2695a071d186f1f1a131fa623024d2d255`.
Archived bytes are unchanged. This documentation check is separate from the
still-unfrozen proof audit. The note rules out only the direct `P := Trace`
motive at the available rank; erasure by reabstracting the target telescope
has not been ruled out.

Root subsequently revised only the prose to prioritize the weaker,
explicitly UNCOMPILED negative right-branch interface
`N(b) = forall q, (Holds(q) -> Bottom) -> Holds(and(b,q)) -> Bottom`,
instead of requiring general `Can2`. The final note build passes
14:12:04–14:12:09 UTC, with all-page inspection 14:12:09–14:12:10, both exit 0;
archive `note.NThP9Q` has result 0 and archive exit 0. It again has 14
nonempty pages and six links. Root visually reviewed pages 9, 10 and 14;
page 8 is byte-identical to its previously reviewed rendering. Worker:
`/tmp/pts-rk-guarded-head-comparison-note.aBICrm`; TeX build:
`/tmp/pts-rk-consistency-note.hxzD3m`. Final source SHA256:
`3837e22f9ca24b90047d642185f8cf1d5c0ef1760254e98020aebe9146af81e2`;
final PDF SHA256:
`ed16138619c9d3ce34cd9a4ba2b521569cb08314909465899015cdbf730552b9`.
Earlier note evidence remains unchanged. Neither this prose update nor its
verification changes the frozen proof scope or claims a proof of `N`.

## Final freeze and immutable verification

All six owners reported successful final modules and standalone assumptions.
The final aggregate covers exactly 93 public proof declarations in order
14 + 5 + 15 + 9 + 37 + 13. Source hashes are in
`frozen-sources.sha256`; the two additive registration hashes are separately
recorded in `frozen-registration.sha256`. The source-scope gate deliberately
accepts only the seven new proof/aggregate files. An initial manual preflight
incorrectly included metadata, emitted `FAIL: malformed frozen-source
manifest`, and is retained as `manifest-preflight-invalid.sha256`. Correcting
the manifest, not the gate, passes. No expensive audit ran against that
malformed manifest; the combined diagnostic command continued to later
checks and its overall exit was 0, not a recorded successful scope check.
The failing subcommand was
`PYTHONDONTWRITEBYTECODE=1 python3 docs/direct-r-handoff/verification/self-consistency-guarded-head-comparison-2026-10-24/gates.py freeze docs/direct-r-handoff/verification/self-consistency-guarded-head-comparison-2026-10-24/frozen-sources.sha256 GuardedHeadComparisonAudit HeadContinuation GuardedComparisonTrace GuardedComparisonRealization GuardedComparisonAgreement GuardedHeadComparison GuardedComparisonObservations`.
Its diagnostic is transcribed above; this manual preflight did not retain
a separate raw log or exit file for that subcommand. The subsequent strict
immutable run records each gate's command, raw log and exit independently.

The final observation source matches its successful attempt03 exactly;
all 13 standalone reports are closed. The final realization bytes retain
only the explicitly recorded removal of a trailing blank line relative to
its worker snapshot. The independent fresh build uses the corrected bytes.
All other frozen owner hashes match, as do the exact additive registrations.

`ARCHIVE-WORKERS.sh` passes with archive `workers.p13WdR`: 287 exact
source/evidence files from the four frozen workers, with stable file lists
and source hashes. Its 34 raw stage records comprise 17 valid successful
proof/check attempts, one successful dependency preparation, 11 compiler
failures, four deliberate exit-143 interruptions, and one INVALID nominal
zero-exit observation attempt02. The latter's overwritten raw evidence and
explicitly partial observed excerpts are retained without reclassification
as a success or an intact original log. No compiled cache is archived.

Authorized `ISOLATE.sh` launched 13:11:12 UTC, record `isolation.oHyAaQ`,
exact-baseline snapshot `/tmp/pts-rk-guarded-head-comparison-snapshot.e2Pshm`.
Its unchanged immutable audit passes initial old-body, exact-declaration,
additive-registration, safety/whitespace, complete frozen-ZFC and pristine
build/kernel gates. Fresh compilation starts 13:11:47 UTC in
`/tmp/pts-rk-guarded-head-comparison-fresh.fxm8AE`; pristine tree is
`/tmp/pts-rk-guarded-head-comparison-pristine.SRZ7kZ`. Inner logs are
`_build/self-consistency-guarded-head-comparison-audit.WWId6b` in the snapshot.
Fresh compilation PASS 13:11:47–13:50:26 UTC (2,319 seconds); the exact
source-mapped closure gate passes with 45 modules and 94 closed reports
(93 new aggregate endpoints plus inherited output). The actual mapping in
`closure-reports.log` includes `ComparisonTraceAgreement` and excludes
`RenamingHeadObservation`, `NativeCanonicity`, `ComparisonTraceRealization`
and `ComparisonTraceObservations`. Complete recursive VM-enabled kernel
replay PASS 13:50:26–14:32:13 UTC (2,507 seconds). The complete raw context
inventory equals freshly rebuilt pristine upstream exactly: only inherited
`functional_extensionality_dep`, with no type-in-type, unsafe (co)fixpoint
or assumed-positivity entry. All 32 inner stages pass; execution, result and
archive exits are 0. The final exact archive is
`isolation.oHyAaQ/audit.nD3IXT`.

All 41 outer stages pass, final exit 0 at 14:32:26 UTC, total 4,874 seconds
from wrapper launch. All 685 isolated source/config/reference inputs remain
byte-identical, and all 595 live non-Agda proof/config/reference inputs match
the checked snapshot. Original-kernel and all 95 frozen-ZFC-file checks pass;
registration remains precisely additive. The 90 live Agda hashes are also
unchanged, an observation only, not a new Agda build. HEAD is unchanged.

All 14,105 original index entries and full flags are preserved, with zero
baseline or pre-run additions and unchanged cached binary diff. The original
raw index checksum is unchanged during the audit. The private copied index
has a changed raw checksum but identical semantic entries and full flags;
no diagnosis of its other raw metadata is asserted. No index, commit, push
or cleanup operation was issued.

Post-run read-only checks additionally compare all 40 final raw log/status/
hash files against the outer archive and compare the complete frozen driver
tree with `diff -r`: all pass, exit 0. Both additive registration hashes also
pass again. The wrapper already records byte-exact inner-to-outer archive
equality. No active driver or frozen proof source was modified.

Root's post-handoff checks, recorded 14:35:47 UTC, all returned exit 0:

```sh
git diff --check -- docs/direct-r-handoff/STATE.md docs/direct-r-handoff/BUILD.md docs/direct-r-handoff/DECISIONS.md theories/self_consistency/README.md theories/self_consistency/EVIDENCE.md theories/self_consistency/DIRECT_ROADMAP.tex theories/self_consistency/dune theories/self_consistency/Audit.v
shasum -a 256 -c docs/direct-r-handoff/verification/self-consistency-guarded-head-comparison-2026-10-24/frozen-sources.sha256
shasum -a 256 -c /tmp/pts-rk-guarded-head-comparison-note.aBICrm/outputs.sha256
```

The first emitted no whitespace diagnostics; all seven frozen proof files
and both final note outputs reported OK. These are read-only final checks,
not another compilation. STATE/BUILD/EVIDENCE now record the completed audit
and explicitly separate the uncompiled weaker negative-suffix next target.
