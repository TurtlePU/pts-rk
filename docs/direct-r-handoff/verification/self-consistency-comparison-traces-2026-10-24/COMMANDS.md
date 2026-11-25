# Comparison-trace continuation — 24 October 2026

Fresh scoped evidence; earlier proof bodies, verification records and all
concurrent work are preserved. No publication, index mutation or cleanup.

## Baseline and preparation

```sh
bash docs/direct-r-handoff/verification/self-consistency-comparison-traces-2026-10-24/CAPTURE.sh
bash docs/direct-r-handoff/verification/self-consistency-comparison-traces-2026-10-24/PREPARE.sh
```

Baseline capture PASS, 07:27:07–07:27:18 UTC, exit 0: 666 existing source and
configuration paths (563 Rocq, 90 Agda, one MM0, 12 configuration files),
including vendor sources and dune-project. Each path has an exact hash;
one compressed source-only archive preserves all original bytes. Capture
checks source stability after archiving and refuses to overwrite the
baseline. Original self-consistency Audit/Dune and combinatory Dune snapshots,
HEAD, worktree status, index entries/flags/cached diff, disk and pinned
toolchain are retained. HEAD is
`0b1bba84aad6d1bb63383223a3fd94121342c626`.

Index entries and raw checksum were unchanged during capture. Raw index
checksums are observations, not proof-input invariants: the preceding
checkpoint diagnosed private-copy stat-cache refresh without semantic index
changes. This continuation will preserve original entries, flags and the
cached diff, recording independent additions explicitly; it will not restore
an index or misclassify a stat refresh as a changed proof.

All seven preparation stages pass at 07:29:17–07:29:18 UTC: shell syntax,
all 27 gate regressions, refused unfrozen audit/worker archive (expected exit
2), protected baseline (2), rejected malformed kernel inventory (1), and
unchanged baseline hashes (0). Exact commands/times/exits and driver hashes
are retained in preparation. These are scaffold checks, not proof compilation.

The preceding robust audit design is reused: complete public Check/Print
coverage, including proof-mode Definitions/Fixpoints; exact additive
registration; all preceding bodies; original kernel and frozen ZFC; fresh
absolute compilation with complete source mapping and exact closed-report
count; full recursive VM-enabled kernel checking; complete raw inventory
equality with freshly built pristine upstream; and immutable source/driver
snapshots checked before and after. No proof gate is weakened. Worker archives
retain exact failed and successful attempts without compiled objects.

## Initial scope and coverage preparation

Root authorized ComparisonTraceAgreement, ComparisonTraceRealization and
ComparisonTraceObservations, aggregate ComparisonTraceAudit, and alias
comparison-trace-audit. Their Dune registration and the single full-Audit
import are precisely additive; the registration gate passes. The aggregate
now contains exact Check/Print coverage of all 71 public proof declarations:
31 agreement, 15 realization and 25 observation endpoints. The declaration
scanner includes proof-mode Definitions/Fixpoints. Coverage and registration
gates pass. At this preparation stage exact source hashes awaited the explicit
final freeze, and the audit launcher refused to run before that freeze.

The baseline already includes the independently created Agda modules
CombinatorySLogical, CombinatoryTransport and NormalizedModelLogical. No Agda
check is claimed. Any further concurrent old-source change must be reviewed
explicitly; no silent baseline update or proof-gate bypass is allowed.

## Authorized exact-baseline isolation

A later read-only preservation check found independent edits to
CombinatorySLogical.agda and Everything.agda. Root authorized reconstructing
the exact original source archive in a fresh directory and overlaying only
the three frozen new modules, their aggregate and precisely additive
Audit/Dune files. Unlike the preceding checkpoint, this requires no successor
baseline and no old-source hash exceptions. Every original source/configuration
gate still checks the captured bytes. Current Agda edits remain untouched;
their before/after hashes are observations, not a new Agda verification.

ISOLATE.sh implements that procedure and refuses to launch while the scope
is unfrozen. It retains exact overlay inputs, script, commands, times,
statuses and byte-checked outer archive copies, including failed audits.
Final live non-Agda source/configuration hashes must match the checked
snapshot. The copied index must retain all semantic entries and complete
entry flags; the original index must preserve existing entries/flags and its
cached diff, with independent additions inventoried. Raw checksums are
recorded separately because stat-cache refreshes are not proof changes.
Shell syntax and the expected unfrozen refusal have been checked; no proof
build or isolated run has been launched.

Before final freeze, root authorized increasing the fresh compile and full
recursive kernel time limits to 10,800 seconds each. The constructor fallback
already requires several minutes per tag family; these explicit resource caps
allow the same complete checks to finish. The pristine build/check caps remain
600 seconds, and coverage, source preservation, VM/kernel checking, raw
inventory comparison and all other proof gates are unchanged. This is not a
verification result; every actual timeout or failure will still be retained.

## In-progress structural proof checks

No full-module or final-audit success is claimed here yet. Root's isolated
observation prefix, including arbitrary-context Holds formation, generic
observation/refutation typing and both forward reduction laws, passes
`bash /tmp/pts-rk-comparison-observations.tfMmUF/PREFIX.sh 02`,
07:54:19–07:54:20 UTC, exit 0. Prefix attempt 01 exposed a `change`
placeholder elaboration error; its source and log are retained. The earlier
smaller integration-prefix attempt 01 also passed, before dependent imports
and forward laws were added.

The independent formation scratch in
`/tmp/pts-rk-comparison-formations.8utdMl` passes at
07:56:59–07:57:41 UTC, exit 0: generic Holds and both closed interface types
at exact rank 7, with three closed Check/Print reports. It imports only
previously checked dependencies, not the unfinished comparison-trace
agreement/realization modules. This validates formation, not inhabitants.
The same worker's separate pair/pair constructor formation passes at
08:01:40–08:02:40 UTC, exit 0, with one closed report. Its original-rule
proof handles all ten binders and the literal pair/pair Zip/conjunction
operations; it does not establish the constructor inhabitant.

Large-checker attempts and structural replacements remain under development;
their exact failed/interrupted records will be archived at freeze. No old
proof or gate is replaced to obtain these checks. The note-build driver has
been prepared and syntax-checked, but no updated note or PDF is claimed yet.

## Completed agreement and observation-prefix workers; final scope still pending

ComparisonTraceAgreement attempt12 PASS, 08:20:02–08:24:37 UTC (275s),
31 public endpoints. Final source SHA256:
`d12b2e34200b78ea54df3aadc0798242c8ffc36fd77577854f156c5fd9d8c30b`.
All31 assumption reports pass/closed at 08:24:52–08:24:58. Its worker
`/tmp/pts-rk-comparison-agreement.A9kmWm` contains exact source/commands,
all successful pieces and failed/interrupted attempts. The final module
has no scratch imports or whole-value checker calls. Native wf is used only
for its proved closed assembly; the public application theorem has no wf
premise. The forward fold and three handler laws are included.

`bash /tmp/pts-rk-comparison-observations.tfMmUF/TRACE-PREFIX.sh 01`
PASS 08:25:15–08:26:36 (81s), 21 endpoints through both closed
rank-seven observation/refutation operations and their forward laws. This
prefix imports the final agreement object but omits standard realization.
`bash /tmp/pts-rk-comparison-observations.tfMmUF/PREFIX-ASSUMPTIONS.sh 01`
PASS 08:39:52–08:39:56 UTC, exit 0: all 21 prefix endpoints have closed
assumption reports. This does not verify the omitted standard-realization tail.
Complete constructor realization and the full root module are still pending;
the fresh scoped audit remains unfrozen/unlaunched.

Roadmap/README now mark agreement proved and constructor assembly pending.
`bash docs/direct-r-handoff/verification/self-consistency-comparison-traces-2026-10-24/NOTE.sh`
PASS 08:28:59–08:29:05 UTC. Worker
`/tmp/pts-rk-comparison-traces-note.ruXmjT` retains exact input, TeX logs,
versions and output hashes; actual TeX build is
`/tmp/pts-rk-consistency-note.msgryp`. Inspection passes 12 nonempty pages,
six links, required text/mathematics and all-page rendering. Page6 was
visually reviewed. This note does not claim constructor realization or
uniform bounded consistency.
The exact source, driver, logs, input/output hashes and extracted PDF text
are preserved in `note.GxkKep`; every copied file was compared byte-for-byte
with the worker. Rendered images and compiled TeX caches are not archived.

## Final source freeze and fresh audit

All three full modules passed before the explicit final freeze. Realization
attempt07 PASS 08:32:44–08:57:32 UTC (1,488s), followed by all 15 closed
assumption reports at 08:58:19–08:58:22. Observation attempt03 PASS
09:00:51–09:02:11 (80s), all 25 endpoints. Observation attempt02 was
deliberately interrupted with exit 143 after the checked 21-endpoint prefix
while elaborating the first standard-agreement proof; its exact source and
interruption record remain archived. The successful replacement only makes
two proof instantiations explicit; statements, programs and API are unchanged.

The immutable manifest contains the three final sources and the 71-endpoint
aggregate. All exact source hashes, declaration coverage, additive registration,
safety, whitespace and 27 gate regressions pass. No proof driver or proof
source will be changed during the run.

```sh
bash docs/direct-r-handoff/verification/self-consistency-comparison-traces-2026-10-24/ARCHIVE-WORKERS.sh
bash docs/direct-r-handoff/verification/self-consistency-comparison-traces-2026-10-24/ISOLATE.sh
```

Worker archive PASS 09:03:11–09:03:41 UTC, exit 0: `workers.KHvasg`.
All eight roots have byte-exact source, command, script and log copies,
including `.runner` drivers; compiled caches are excluded. The status manifest
records all 105 worker stages: 30 successful, 41 exit 1, 32 explicitly stopped
with exit 143, one exit 2 and one timeout 124; none has an incomplete status.
These include optional scratch experiments, not 105 final proof builds.
The incomplete native pair-constructor and all-tag context experiments are
not shipped or claimed as theorems; their failed attempts remain evidence.

Isolation began at 09:03:56 UTC, record `isolation.k7156u`, exact-baseline
snapshot `/tmp/pts-rk-comparison-traces-snapshot.FWN0wS`. The original
666-path archive and six-file overlay, copied-index semantic mapping and
all initial proof gates pass. Pristine build/check pass at 09:04:18–09:04:27.
Fresh build directory is `/tmp/pts-rk-comparison-traces-fresh.HS5oFM`, inner
logs are `self-consistency-comparison-traces-audit.YwabSw` under the snapshot's
`_build`, and the inner archive is `audit.IEHSNd`. Fresh compile PASS
09:04:27–09:36:56 UTC (1,949s). The exact closure/source/report gate passes:
40 compiled modules and 72 closed reports, covering all 71 new public
endpoints plus one inherited report. Recursive VM-enabled kernel checking
PASS 09:36:56–10:01:35 UTC (1,479s), followed by exact complete raw pristine
inventory equality and original-kernel preservation. All unsafe inventory
categories are absent.

The subsequent frozen-ZFC gate fails because the source-only isolation
omitted three tracked reference documents: `BZC_AUDIT.md`, `FOUNDATIONS.md`
and `README.md` under `theories/ZFC_model`. The exact failure contains only
their apparent deletion from the isolated tree; live frozen-ZFC comparison
passes. The immutable audit and outer isolation both remain **exit 1**.
Their complete failed logs are retained in `isolation.k7156u/audit.IEHSNd`;
inner archive exit is 0 and outer byte-for-byte archive comparison passes.
Compilation/kernel success is not relabelled as original-wrapper success.

## Separately verified completion of the preservation gates

```sh
bash docs/direct-r-handoff/verification/self-consistency-comparison-traces-2026-10-24/FINALIZE.sh
```

Root authorized a separate source-only finalization tree, leaving the failed
snapshot and every original driver untouched. Its exact 670 checked inputs
are reconstructed from the original baseline and archived six-file overlay;
only the three omitted documents are added, directly from committed `ffa7131`.
The unchanged full frozen-ZFC Git comparison then passes. No proof input,
typing rule, mathematical check or original source hash is relaxed.

Completion PASS 10:07:43–10:08:01 UTC (18s), exit 0, all **63** stages:
`finalization.BMcDxl`, source-only tree
`/tmp/pts-rk-comparison-traces-finalization.b57Mnm`. The immutable completion
driver and exact commands/times/statuses are archived there. It validates
the recorded successful proof stages and precise omission scope, exact
kernel/pristine/driver/archive bytes, all 40 unchanged compiled `.vo` hashes,
and identical complete closure/source/report output. It reruns all remaining
source/frozen-body/registration/driver checks plus full public coverage;
673 completed-tree inputs and all 580 live non-Agda proof/configuration
inputs remain exact. The original failed snapshot and evidence remain
unchanged. No expensive proof replay was repeated, because all checked
proof inputs, compiled objects and kernel evidence remain byte-identical.

Both private copies preserve all 12,431 semantic index entries and full
entry flags. All original live entries/flags and the cached binary diff are
preserved; there are zero additions during the audit/finalization interval.
Relative to the initial 07:27 capture, 532 pre-run empty-blob intent-to-add
entries are separately inventoried. These include combinatory integration
evidence and this continuation's earlier scaffolding/new modules; they are
not attributed to a particular actor or solely to Agda. No staging, commit,
push, reset or index restoration command was issued by this continuation.
Raw private-index checksums differ while their semantic entries/flags agree;
raw checksums remain observations, not the preservation criterion.

The 90 live Agda hashes are identical before and after this run; their earlier
independent changes are preserved, and no new Agda verification is claimed.
This is a fresh scoped Rocq audit, not a full-repository CI claim. Future
isolated runs must include the tracked frozen-ZFC reference documents in
their fixture. The original incomplete fixture/driver and failed result are
retained faithfully, not silently repaired or reclassified.

## Final note build (separate from the proof audit)

After all three owner modules passed, the note and roadmap were updated
without changing frozen proof sources or drivers. NOTE.sh PASS
09:06:29–09:06:35 UTC: 12 nonempty pages, six links, required text and
mathematics, and all-page rendering; pages 6, 7 and 12 visually reviewed.
Worker `/tmp/pts-rk-comparison-traces-note.ix6Qs0` and actual TeX build
`/tmp/pts-rk-consistency-note.H5Zoki` are retained. The byte-exact source,
script, logs, input/output hashes and extracted-text archive is `note.Rapgho`.
The source/hashes and scoped prose whitespace check pass. Rendered images
and compiled TeX caches are not copied into the evidence archive.

The earlier 13-page layout intermediates are retained in `note.lTPV7U`
(worker suffix `ZpVYaJ`) and `note.42d0Ut` (`Uuc7pe`); the earlier
pre-realization build remains in `note.GxkKep`. These are documentation
iterations, not proof retries, and none alters the immutable proof audit.

## Final handoff checks

At 10:10:20 UTC, the following broad whitespace inspection exits 2:

```sh
git diff --check -- theories/self_consistency docs/direct-r-handoff/STATE.md docs/direct-r-handoff/BUILD.md docs/direct-r-handoff/DECISIONS.md docs/direct-r-handoff/verification/self-consistency-comparison-traces-2026-10-24
```

Its only diagnostics are the trailing argument-separator spaces in seven
immutable preparation `.command` records: baseline-unchanged, gate-regressions,
malformed-inventory, protected-baseline, syntax, unfrozen-audit and
unfrozen-worker-archive. Their original bytes are retained, not reformatted.
The separately scoped authored-source/prose/driver check exits 0:

```sh
git diff --check -- theories/self_consistency docs/direct-r-handoff/STATE.md docs/direct-r-handoff/BUILD.md docs/direct-r-handoff/DECISIONS.md docs/direct-r-handoff/verification/self-consistency-comparison-traces-2026-10-24/COMMANDS.md docs/direct-r-handoff/verification/self-consistency-comparison-traces-2026-10-24/FINALIZE.sh
```

Final frozen-source and note input/output SHA256 checks also pass. No proof
source, compiled object, frozen driver or archived result was changed during
handoff editing. The broad whitespace diagnostic is not relabelled a pass.
