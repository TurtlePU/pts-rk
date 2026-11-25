# Contextual term identity and universe substitution — 26 October 2026

## Accepted implementation and proof boundary

The existing contextual interpreter extends from 571 to 730 lines. It
interprets literal unguarded source term identity and universe substitution,
including their original computed-classifier paths. Source signatures and
guards are unchanged. The 217-line examples retain the preceding 182 lines
verbatim and add six reflexivity assertions: 31 total, 29 reflexivity and
two derived-path assertions. No module or aggregate import is added.

The carried native classifier is computed independently of the synthesized
source classifier. Its source-graph coherence and native membership are
proved separately, yielding source typing preservation. The ordinary term
action supplies only native operation laws, independently realized by the
actual normalized operations. Its generic interface does not assume native
operation agreement; the concrete native operation is literally M.subTm.
Graph totality, functionality, source guards and preservation are outputs.
Independent signature, mathematical and final live-source reviews pass.

This is a structural source sub-signature, not full PTS interpretation,
source completeness, equality reflection or internal consistency.

## Baseline and toolchain

`bash docs/direct-r-handoff/verification/combinatory-term-actions-2026-10-26/BASELINE.sh`
captures the baseline in `baseline/`, including scoped status/diff, HEAD,
cached diff, source bytes and the preceding accepted source manifest check.
Root/development READMEs, latest STATE/DECISIONS/BUILD, Dune, tool versions
and preceding failed compiler diagnostics were read before editing.
Existing and concurrent self-interpreter work is outside this proof change.
No commit, staging, index-writing command, reset or push was performed.

Pinned compiler: Agda 2.8.0-3d04bac at
`/tmp/pts-rk-agda-2.8.0.MvVO53/agda`; Cubical v0.9 at
`/tmp/pts-rk-agda-2.8.0.MvVO53/cubical`, commit
`b150186d2544e7efeddd31e5d14a8b9ecbb100f7`.
Ordinary probes reuse only preceding accepted dependency interfaces from
`/tmp/pts-rk-combinatory-agda.G2lWPq/source`; they do not establish freshness.
Every check retains frozen sources, exact command, start/end, exit and log.
The clock jump between the early and later checks is not compiler runtime.

## Ordinary checks and unsuccessful probes

- `classifier/COMMANDS.md`: independent carried classifier, four attempts.
  Attempt 01 is a genuine termination rejection caused by an inferred
  synthesized source endpoint. Attempt 02 has a path-versus-interval type
  error. Semantic-only path following fixes it. Attempt 03 passes
  00:19:56–00:20:24 UTC (28s), 667 lines; cleanup 04 passes
  00:22:31–00:22:56 (25s), 664 lines. Both have exit 0 and zero warnings.
  Both checks of the unchanged 182-line examples pass as recorded there.
- `term-action/COMMANDS.md`: twelve attempts; six pass, four exhaust the
  3GiB heap (exit 251), two reach their 180s caps (exit 124). An unused
  generic term/native-agreement field caused expensive unfolding even
  without an interpreter. Removing that field retains every ordinary law
  and the actual native realization. Universe-only 09 passes in 19s;
  direct-native combined 10/11 time out. Combined 12, using the carried
  classifier and abstract ordinary action, passes 05:06:54–05:07:17 UTC
  (23s), exit 0, zero warnings. Its exact 730-line source is installed;
  SHA256 `9dd92dfc3905a89d77a6847b63d5cf20c2f0ed9905375753d299e002f96f1716`.
- `eta-pair/COMMANDS.md`: four scratch-only context-reconstruction attempts
  exit 42 before termination checking, on elaboration order/endpoint
  reduction. None is installed. These failures and resource limits are
  not mathematical impossibility results.

Root regression commands (240s, 3GiB, ordinary safe checking):

```sh
bash docs/direct-r-handoff/verification/combinatory-term-actions-2026-10-26/CHECK-EXAMPLES.sh /tmp/pts-rk-term-examples-20261026-01 /tmp/pts-rk-combinatory-agda.G2lWPq/source
bash docs/direct-r-handoff/verification/combinatory-term-actions-2026-10-26/CHECK-EXAMPLES.sh /tmp/pts-rk-term-examples-20261026-02 /tmp/pts-rk-combinatory-agda.G2lWPq/source
bash docs/direct-r-handoff/verification/combinatory-term-actions-2026-10-26/ARCHIVE-EXAMPLES.sh
```

Attempt 01 checks core 664/examples 203, 05:06:09–05:06:45 UTC, 36s.
Attempt 02 checks final core 730/examples 217, 05:10:25–05:11:00 UTC, 35s.
Both exit 0 with zero warnings; exact evidence is in `examples/`.

## Fresh complete acceptance

```sh
AGDA_BIN=/tmp/pts-rk-agda-2.8.0.MvVO53/agda CUBICAL_DIR=/tmp/pts-rk-agda-2.8.0.MvVO53/cubical bash theories/CombinatoryLogic-rk/check-agda.sh
```

Scratch: `/tmp/pts-rk-combinatory-agda.btjYWx`. PASS 05:11:01–05:18:44 UTC,
463s, exit 0 and zero warnings. The unchanged driver
copies sources, isolates compiler configuration/data, ignores interfaces,
and checks the complete import closure with `--safe`. All 106 live modules
occur in the fresh log and match their checked copies. `CHECK-SOURCES.sh`
also checks 153 HEAD-original
Agda/Rocq/MM0/Dune bodies, all 103 other preceding Agda bodies, the aggregate
imports, preceding examples and unchanged safe driver.

## Note and PDF

```sh
bash theories/CombinatoryLogic-rk/build-note.sh
swift docs/direct-r-handoff/verification/combinatory-term-actions-2026-10-26/inspect.swift /Users/akuklev/air/pts-rk/theories/CombinatoryLogic-rk/CombinatoryPTS-rk.pdf /tmp/pts-rk-combinatory-note.KkWHUK/inspection
```

First successful build: `/tmp/pts-rk-combinatory-note.OMEFkP`,
05:11:02–05:11:17 UTC, 15s; retained in `note-attempt-01`.
Final build: `/tmp/pts-rk-combinatory-note.KkWHUK`,
05:12:36–05:12:52 UTC, 16s; build and validation both exit 0.
Final source differs only by the reviewed precision edit “source typing
preservation”. Inspector exit 0: 30 pages, 72 Rocq/83 Agda badges, 182 links,
complete three-page MM0 appendix. Every page renders; pages 13–14 directly
reviewed. Introduction/future are byte-identical; 155 proof directives remain.
One inherited underfull hbox only. Final excerpt source manifests pass.
See `VISUAL.md`; the interpreter explanation is the only changed note prose.

## Final archival gates and remaining work

```sh
bash docs/direct-r-handoff/verification/combinatory-term-actions-2026-10-26/ARCHIVE.sh /tmp/pts-rk-combinatory-agda.btjYWx /tmp/pts-rk-combinatory-note.KkWHUK
bash docs/direct-r-handoff/verification/combinatory-term-actions-2026-10-26/FINAL.sh /tmp/pts-rk-combinatory-agda.btjYWx
bash docs/direct-r-handoff/verification/combinatory-term-actions-2026-10-26/HASH-ARCHIVE.sh
```

ARCHIVE passes 05:20:20–05:20:24 UTC, exit 0. FINAL passes
05:20:28–05:20:32 UTC, exit 0: final source hashes, fresh closure, source
preservation, whitespace and shell syntax checks all pass. HEAD and the
cached diff equal their baseline values. The archive
contains source/evidence only, not compiler caches. HASH-ARCHIVE generates
and verifies the immutable-payload manifest. Global handoffs are
excluded from the final source manifest because other developments update
them concurrently. No Rocq/MM0/full-repository CI rerun or new assumption
report is claimed.

First remaining proof gate: literal term-substitution composition. Extend
the ordinary term action with the independently realized native composition
law; interpret its classifier via displayed-image composition and prove
membership using propositional fibres. This is a proposed next construction,
not yet checked. Comprehension/decoding paths, products/application, the full
S classifier, source completeness and equality reflection remain open.
