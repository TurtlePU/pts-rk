# Literal contextual term composition — 26 October 2026

## Construction and scope

ContextualGraphInterpretation extends 730 to 771 lines; examples extend 217
to 247 lines, retaining all preceding examples and adding four refl assertions
(35 assertions total). Source tm-comp and its tyOf clause are literal matches
to Combinatory.agda. TermAction supplies ordinary target composition, realized
by existing M.tm-comp; displayed-image composition interprets the classifier.
Coherence and membership are proved separately. No new module/import, guard,
axiom, unsafe pragma or assumption of interpreter soundness is added.
This discharges one structural equation toward introduction goal 1, not the
full interpretation, Church realization or source completeness.

Root/development README, STATE/DECISIONS/BUILD, source signatures, Dune,
working diff and preceding diagnostic logs were inspected. No commit, push,
staging or index-writing action. Baseline core/examples and final sources
are saved once; incremental runs retain their commands, timings and logs.
All 104 other Agda sources equal the preceding accepted snapshot
/tmp/pts-rk-combinatory-agda.btjYWx/source (unchanged-agda.txt).

## Incremental checks

Pinned Agda 2.8.0-3d04bac and Cubical v0.9
b150186d2544e7efeddd31e5d14a8b9ecbb100f7.

```sh
AGDA_BIN=/tmp/pts-rk-agda-2.8.0.MvVO53/agda CUBICAL_DIR=/tmp/pts-rk-agda-2.8.0.MvVO53/cubical PTSRK_AGDA_SECONDS=900 bash tools/check-agda-dev.sh ContextualGraphExamples.agda
# Subsequent two runs omit PTSRK_AGDA_SECONDS (180s default).
```

1. incremental-01: compiler exit 0, 254.409s including cold dependencies;
   helper exit 2 because the regression file/comment changed after snapshot.
   Diagnostic only, not current acceptance.
2. incremental-02: exit 42, 22.483s; duplicate exported helper module G in
   the new example block. Renamed CG; core was accepted without correction.
3. incremental-03: compiler/helper exit 0, 32.557s, frozen final sources,
   all four new tests pass. This is cached incremental feedback only.

## Fresh acceptance

```sh
AGDA_BIN=/tmp/pts-rk-agda-2.8.0.MvVO53/agda CUBICAL_DIR=/tmp/pts-rk-agda-2.8.0.MvVO53/cubical bash theories/CombinatoryLogic-rk/check-agda.sh
```

Launched attached session 98085; fresh directory
/tmp/pts-rk-combinatory-agda.c2s4ON. PASS 07:25:25–07:32:37 UTC (432s), exit 0, zero warnings.
Result retrieved immediately in the attached session; archival retrieval stamp
is retained in aggregate/retrieved.txt. All 106 project modules are checked.
The driver is unchanged; --safe --ignore-interfaces, copied full source
closure, isolated data/config and live/copied-source manifests are retained.

## Note and inspection

```sh
bash theories/CombinatoryLogic-rk/build-note.sh
swift docs/direct-r-handoff/verification/combinatory-term-actions-2026-10-26/inspect.swift theories/CombinatoryLogic-rk/CombinatoryPTS-rk.pdf /tmp/pts-rk-combinatory-note.mqFcga/inspection
```

Initial note build exit 12: sandbox prevented LuaTeX font-cache access.
Authorized escalation retry PASS, build/validation exit 0,
07:26:22–07:26:36 UTC. Build directory /tmp/pts-rk-combinatory-note.mqFcga.
One inherited underfull hbox; no new warning. Initial Swift inspection exit 1
on sandboxed compiler cache; authorized retry exit 0. All 31 pages render,
three-page appendix, 72 Rocq/83 Agda badges, 182 links; introduction/future
byte-identical and all 155 preceding proof directives retained. Updated page
14 visually reviewed. No new proof badge/module is claimed.

No Rocq/MM0/full-CI rerun or new Rocq assumption report: those proof sources
are unchanged. Next structural gate is comprehension (eta-pair/pair-comp),
followed by contextual decoding paths; prior elaboration/resource failures
remain diagnostics, not impossibility proofs. Full logical constructors,
application, S classifier, adequacy and Church realization remain open.
