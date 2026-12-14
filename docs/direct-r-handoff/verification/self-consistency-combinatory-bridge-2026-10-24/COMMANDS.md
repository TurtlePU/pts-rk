# Combinatory bridge toward uniform internal soundness — 24 October 2026

Checked checkpoint: 77 new endpoints, 54 fresh dependency modules, 78 closed
reports, complete recursive kernel/pristine and preservation gates PASS.
The first pre-compilation whitespace failure is retained separately. Root owns
proof sources and registration; this evidence work does not modify them, the
index, commits or concurrent work. All preceding records are retained.

## Baseline

```sh
bash docs/direct-r-handoff/verification/self-consistency-combinatory-bridge-2026-10-24/CAPTURE.sh
```

PASS 10:50:02–10:50:17 UTC, exit 0, all 34 capture stages. HEAD is
`0b1bba84aad6d1bb63383223a3fd94121342c626`. The one-shot driver refuses to
overwrite the baseline. Exact commands, times, statuses and its own source
are retained under `baseline`.

The source-only byte archive contains 674 inputs: 567 Rocq sources, 90 Agda,
one MM0 source, 13 build/workflow configuration files, and three Markdown
documents in the frozen ZFC reference. Every path has a SHA256 hash and the
live bytes are checked again after archiving. All **95 tracked frozen-ZFC
files**, including its documentation, are covered and match committed
`ffa7131`. This explicitly prevents the preceding source-only isolation's
documentation omission; the entire frozen-directory gate is unchanged.

Original self-consistency Dune/Audit and combinatory Dune are separately
snapshotted. Full Git status (6,579 entries), complete raw/stat/numstat diff
summaries, registration diff, cached binary diff, versions and disk observations
are archived instead of flooding terminal output. Existing changes are not
staged, reset or attributed to this continuation.

All 13,547 semantic index entries, full entry flags, cached binary diff and
the observed raw checksum remain unchanged during capture. Future checks must
preserve entries/flags/cached diff and separately record any observed additions;
raw-index stat/cache changes must not be confused with proof-input changes.

Recorded toolchain: Rocq 9.2.0, OCaml 4.14.2, Dune 3.23.1, Stdlib 9.1.0 and
Equations 1.3.2+9.2 (full package list retained); optional existing Agda executable
reports 2.8.0-3d04bac and Cubical revision
`b150186d2544e7efeddd31e5d14a8b9ecbb100f7`. No new Rocq/Agda check is implied
by recording versions.

## Fixture and inherited gate preparation

```sh
bash docs/direct-r-handoff/verification/self-consistency-combinatory-bridge-2026-10-24/VERIFY-BASELINE.sh
```

PASS 10:52:15–10:52:20 UTC, exit 0, all 28 preparation stages. The 27 inherited positive/mutation gate
tests pass, including proof-mode Definitions/Fixpoints, exact public Check/Print
coverage, additive registration, full raw inventory equality and unsafe-category
rejection. The protected baseline refuses overwrite (expected exit 2); malformed
inventory is rejected (expected exit 1).

A fresh source-only fixture is extracted and every archived input is checked.
The **unchanged whole-directory frozen-ZFC comparison passes in that fixture**,
as does original-kernel preservation. A private Git index is used; both private
and live semantic entries/full flags remain identical, and the live cached diff
is unchanged. Driver and fixture hashes remain exact. This preparation performs
no proof build or recursive kernel check.

At this preparation checkpoint `SCOPE.sh` was explicitly unfrozen with no
modules, aggregate or alias. After root freezes actual proof modules, the fresh audit will reuse
complete declaration coverage, precisely additive registration, all prior-body
hashes, fresh absolute dependency compilation, complete recursive VM-enabled
kernel checking, freshly built pristine inventory equality, and exact source/
driver/worker archival. No existing gate is weakened and no prior evidence is
overwritten. No final proof driver was launched at this checkpoint.

## Proposed scope and immutable audit drivers

The root subsequently selected `InternalHeadObservation`,
`RenamingHeadObservation` and `NormalFormCoherence`, with the aggregate
`CombinatoryBridgeAudit` and alias `combinatory-bridge-audit`. At this preparation
stage `SCOPE.sh` remained unfrozen pending complete owner compilation and
endpoint inventories. `WORKERS.sh` listed all three reported worker roots;
the authorized freeze and completed archival are recorded below.

`AUDIT.sh` snapshots its complete proof driver before running. `RUN-AUDIT.sh`
retains the original declaration, old-body, additive-registration, fresh closure,
complete recursive VM-enabled kernel and pristine-inventory gates. Every driver
and archived log copy is byte-compared. The full frozen-ZFC check now also runs
before expensive proof compilation; its post-kernel check is retained.

`ISOLATE.sh` reconstructs the exact captured baseline and permits only the three
new modules, aggregate and precisely additive Dune/Audit overlay. All frozen-ZFC
documentation is already in that baseline. It checks semantic index entries and
full flags, preserving baseline and pre-run entries and separately recording
additions; cached diffs must be unchanged. Raw index checksums are observations,
not equality requirements. Independent live Agda changes are only observed, not
claimed as newly verified. Worker logs are byte-exact; whitespace checks apply
only to authored source and scripts, never to captured logs.

```sh
bash docs/direct-r-handoff/verification/self-consistency-combinatory-bridge-2026-10-24/PREPARE-SCOPE.sh
```

PASS 11:02:04 UTC, exit 0, all eight expected-status stages in
`scope-preparation.DskLPL`, including all 27 inherited gate regressions. Each
unfrozen audit/isolation/archive launcher and direct runner correctly returns
exit 2 without creating a proof run. Exact driver copies, hashes, commands and
results are retained there.
No fresh proof audit can launch until the scope flag and exact frozen source
manifest are supplied after the root's explicit authorization.

## Documentation build (separate from the proof audit)

`NOTE.sh` reuses the preceding Markdown-TeX build and unchanged all-page PDF
inspection. It records exact source, driver, PDF, build/inspection commands,
times, exits, logs and extracted text in a fresh `note.*` archive, comparing
every copied byte. Rendered image and TeX caches remain outside the repository.
It additionally verifies source/driver stability after inspection. This is a
separate documentation build, not part of the immutable proof driver.

```sh
bash docs/direct-r-handoff/verification/self-consistency-combinatory-bridge-2026-10-24/NOTE.sh
```

After the root's note-ready instruction, PASS 11:09:42–11:09:48 UTC, build,
inspection and archive exits 0: 13 nonempty pages, six links, required text and
mathematics, and all-page rendering. Worker
`/tmp/pts-rk-combinatory-bridge-note.6kKtvG`, actual TeX build
`/tmp/pts-rk-consistency-note.AWbkIM`, exact evidence archive `note.7HU2Q4`.
Source and driver input-stability checks pass. The root subsequently visually
reviewed pages 1, 7, 8, 9 and 13 and reported good layout.
The fresh proof audit remains unlaunched at this documentation checkpoint.

During the later proof run, root added an explicitly unproved continuation
proposal about a consumer-specific guarded comparison trace. A second NOTE.sh
run PASS 11:21:10–11:21:16 UTC, all exits 0: 13 pages, six links, complete
rendering and source/PDF stability. Worker
`/tmp/pts-rk-combinatory-bridge-note.Qp5T9z`, TeX build
`/tmp/pts-rk-consistency-note.Z4zCrr`, exact archive `note.LXADo2`.
Pages 1–7 are byte-identical to the earlier rendering; pages 8–13 change with
the added prose/reflow. Root visually reviewed final pages 8, 9 and 13 and
reported good layout; previously reviewed pages 1 and 7 are byte-identical.
This is the final note version. The previous
note archive remains intact, and no proof input or audit driver is changed.

## Preliminary registration review

After root created the aggregate and registrations, read-only declaration and
registration gates pass for the proposed 77 endpoints (39 head observations,
20 renaming observations, 18 external normal-form coherence). This counts every
public proof declaration, including proof-mode definitions if present; all
current endpoints are Lemmas/Theorems. Exact Check/Print coverage is present,
self-consistency registration is precisely additive, and combinatory Dune is
unchanged. This is a structural review, not proof compilation. The same gates
will run again after the remaining owner confirms its final successful build
and the root explicitly authorizes freezing and the fresh audit.

## First frozen audit attempt (retained failure)

Root authorized final freeze after all three complete modules passed, with
77 endpoints. `ISOLATE.sh` ran 11:12:34–11:12:57 UTC, exit 1, record
`isolation.LuHijH`, exact-baseline tree
`/tmp/pts-rk-combinatory-bridge-snapshot.u1YPjv`. Baseline/source/index mapping,
whole frozen-ZFC fixture, old bodies, additive registration, public coverage
and source safety pass. The authored-source whitespace gate then rejects a
trailing blank line at aggregate line 166. No Rocq compilation or recursive
kernel check starts in this attempt.

The original source/driver snapshot and raw failure remain unchanged. Inner
logs are snapshot `_build/self-consistency-combinatory-bridge-audit.3IYJjv`;
archive `isolation.LuHijH/audit.lhsTkc`, archive exit 0, outer byte-equality
check exit 0. Root was asked to remove only that aggregate blank line and
authorize the new aggregate hash. The retry is a fresh immutable run
with unchanged gates, not a reclassification of this failed attempt.

## Refrozen retry and worker archive

Root removed only the aggregate's trailing empty line. New aggregate SHA256:
`ffb07df9a2d74b2013f18e41efdefe85e0a68cfb125899cf6977779c57239186`.
Its EOF and scoped whitespace were checked before updating the new-run manifest;
the three owner-module hashes and all audit drivers/gates remain unchanged.

```sh
bash docs/direct-r-handoff/verification/self-consistency-combinatory-bridge-2026-10-24/ISOLATE.sh
bash docs/direct-r-handoff/verification/self-consistency-combinatory-bridge-2026-10-24/ARCHIVE-WORKERS.sh
```

Retry launched 11:14:00 UTC: `isolation.2Al7jz`, snapshot
`/tmp/pts-rk-combinatory-bridge-snapshot.kUjnPx`, fresh build
`/tmp/pts-rk-combinatory-bridge-fresh.jCfLmt`, pristine source
`/tmp/pts-rk-combinatory-bridge-pristine.cetomk`. Immutable inner logs are
snapshot `_build/self-consistency-combinatory-bridge-audit.t7M7pd`; the inner
archive is `audit.ucqLZc`, byte-copied under the isolation record.
All initial gates pass, including old proof bodies, exact 77-endpoint coverage,
precisely additive registration and full frozen-ZFC checks. Pristine build and
recursive kernel pass 11:14:24–11:14:34. Fresh compilation PASS
11:14:34–11:42:52 UTC (1,698 seconds); complete closure/source/report gate
PASS: 54 modules, exactly 78 closed reports including all 77 new endpoints.
Neither ComparisonTrace modules nor NativeCanonicity occur in this closure.
The expensive replay is in existing renaming infrastructure, not the omitted
comparison-trace realization. Full recursive VM-enabled kernel checking PASS
11:42:52–12:03:52 UTC (1,260 seconds). The exact complete raw context inventory
equals the freshly compiled pristine reference: inherited
`functional_extensionality_dep` only, all unsafe categories absent. No inventory
entry is stripped or ignored.

Worker archival PASS 11:14:14–11:14:20 UTC, exit 0, `workers.axRfTm`:
all three workers' source snapshots, exact commands/runners, times, statuses,
versions and raw logs are byte-compared and checked stable. Compiled objects,
dependency caches and glob files are excluded. All 19 actual compile/assumption
records are complete: 12 successes, seven failures, no timeout or interruption.
The separate dependency-copy `prepare` record has start/end timestamps but no
recorded exit; the unmodified driver does not write one. The scanner retains
that missing-exit label rather than inventing a successful historical result.

## Final preservation and handoff

The complete retry PASS 11:14:00–12:04:05 UTC (3,005 seconds), outer exit 0;
all 41 outer stages and all 32 inner stages pass. Inner execution and archive
exits are 0. The original early whitespace failure remains exit 1 and is not
relabelled. No successful proof check is claimed for that failed first attempt.

All 678 snapshot inputs remain byte-identical. All 588 live non-Agda
proof/configuration/reference inputs match the checked snapshot, including the
original kernel, precisely additive registrations, frozen new sources and all
95 tracked frozen-ZFC paths. The complete immutable driver is unchanged.
Exact outer archive copying passes; a final read-only comparison also confirms
all 40 raw log/status/hash files against the original inner run, including
its final result and archive-result records.

All 13,547 original semantic index entries and full flags are preserved, both
against the baseline and against the pre-run state. There are **zero additions**
at either comparison and the cached binary diff is unchanged. The live raw
index checksum also remains the captured checksum. The private copied index's
raw checksum changes, while its semantic entries and full flags are identical;
raw checksums are observations, not the preservation criterion. No attribution
to a specific cache field is made without a separate binary diagnosis. No
index-writing, commit, push, reset or cleanup command was issued.

The 90 observed live Agda hashes are unchanged during the run. This is only a
preservation observation, not a new Agda or full-repository CI verification.
Final new-source hashes and final note source/PDF hashes pass again after the
wrapper completes. Authored-source/script/prose whitespace is checked
separately; captured raw logs retain their original bytes, including any
whitespace emitted by tools.

The new formal checkpoint remains 77 endpoints: internal local head observation
and renaming/Shift transport, plus clearly external normal-form coherence. It
does not construct the missing negative All package or establish uniform
internal bounded soundness/consistency. The note's guarded-trace continuation
is explicitly a proposal, not a compiled theorem in this audit scope.
