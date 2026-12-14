# Contextual associativity and second-projection beta — 25 October 2026

## Scope and baseline

User request: proceed with full QIIRT integration. This continuation extends
the existing contextual interpreter, not a disconnected replacement pilot.
Full original-PTS interpretation remains open.

Root/development READMEs, current STATE/DECISIONS/BUILD, scoped Git status/diff,
Dune, toolchain and preceding evidence were inspected before editing.
BASELINE.sh verifies the preceding final manifest and preserves pre-turn
sources/prose/PDF. HEAD0b1bba84aad6d1bb63383223a3fd94121342c626; all concurrent
changes are preserved. No commit, push, reset or index-writing command was
issued; no whole-index stability assertion is made for this concurrent tree.

## Accepted mathematical extension

ContextualGraphInterpretation grows347→443lines. Two genuine generated source
equations are integrated: substitution associativity and second-projection
beta. Primitive beta-snd retains arbitrary p/q and tyOf follows the supplied q.
beta-snd-derived obtains q from beta-fst and the ordinary pairing guard.
Both variable/second-projection graph endpoints share the same independently
proved opaque native helper; totality/functionality and computed-type
preservation remain outputs of the checked mutual interpreter.

Composition has four ordinary semantic fields: compose, left/right units,
associativity. The native record supplies actual normalized composition and
its existing proofs, not a source interpretation or a preservation premise.
Graph is parameterized by this small record, then fully instantiated and
publicly reexported. The source remains independent; all previous point/path
constructors, source guards and public preservation endpoints remain.
Substitution preservation remains refl. No new active module/import is needed.

ContextualGraphExamples grows110→157lines and retains eleven concrete
native-code tests verbatim. The five old
path-coherence tests are proved parametrically and publicly specialized to
the actual native instance. Six additional tests cover associativity,
arbitrary-q computed-type/native path computation, derived beta computation,
and beta/preservation in the existing genuinely dependent context. Twenty
of the22 assertions are refl; the last two compose already proved paths.
The two new native beta computations are stated pointwise in the interval;
they do not force elaboration of an equality between whole native proof paths.

Two opaque adapters wrap the existing first-projection/type-identity native
proofs and are shared by the interpreter/tests. Their equations and source
guards are unchanged; their proof objects no longer unfold externally.
The corresponding refl tests target these checked adapters, not definitional
unfolding to the underlying C.beta-fst/M.ty-id proof objects. No equality of
normal term/type point computations is weakened by this distinction.

No PTS rule, annotation, conversion, rank system or native typing judgment
is changed. No postulates, holes or disabled checks are added. Independent
read-only review in REVIEW.md checks guard fidelity and noncircularity.

Remaining comprehension/type/term action laws, contextual decoding equations,
logical constructors/application and the full literal S classifier are open.
Native laws or separate fixed-context quotients do not fill these source
clauses automatically. Source completeness/reflection, fully binder-free
normalization and uniform internal consistency are not claimed.

## Individual checks and unsuccessful diagnostics

Pinned Agda2.8.0-3d04bac; Cubicalv0.9 commit
b150186d2544e7efeddd31e5d14a8b9ecbb100f7. All drivers freeze copied source,
isolate configuration/data and use --safe. Active drivers were never edited.

- [Second projection](beta-snd/COMMANDS.md): twelve attempts, including two
  intentional ill-typed diagnostic probes. The mismatched opaque/transparent
  variable endpoint was a real rejected boundary; sharing the same helper
  resolves it. Ordinary11 PASS15:12:18–15:13:04; fresh12
  PASS15:13:41–15:18:21 UTC,280s/35project modules, zero warnings.
- [Associativity](interpretation/COMMANDS.md): seventeen attempts. Source-only
  and native-law checks pass separately; concrete combined adapters stalled.
  The four-field Composition instance and complete generic/native interpreter
  pass. Ordinary16 PASS15:26:06–15:26:55; fresh17
  PASS15:26:25–15:31:03,278s/35project modules, zero warnings. Final431-line
  source SHA256c9be0e204c34d66b3d73826f74c987c30cd576d15f9de95395eee5d209.
  The final443-line source adds only the two checked native-law adapters
  described above; its final verification is recorded below.
  Interactive09 returned process0 but declaration errors/unsolved constraints:
  it is rejected, not a success.
- [Contextual decoding](decoding/COMMANDS.md): helper-only01 PASS39s;
  full El-univ candidates02–04 exit251 after91/94/91s, exhausting3GiB.
  None of those decoding extensions is integrated. Live highlighting reaches
  all mutual bodies but does not identify the later internal bottleneck.
- [Profiling](profiling/COMMANDS.md): non-debug Agda supports definition
  profiles and live interaction highlighting; both were exercised safely.
  The El-univ replay times out90s. A last highlighted expression is evidence
  of checker activity, not a proof that all later checks succeeded.
- [Examples](examples/COMMANDS.md) and their independent
  [live traces](examples-trace/COMMANDS.md) retain all rejected/accepted
  snapshots. Generic path computation avoids premature native unfolding;
  specialization still uses the same fully constructed native instance.

Compiler resource limits do not establish mathematical impossibility.
Interactive acceptance requires checked:true and empty errors/goals/warnings;
ordinary fresh checking is the final acceptance gate.

No Rocq/MM0/full-repository CI rerun or new Rocq assumption report is claimed.

## Final acceptance

Fresh complete106-module aggregate PASS15:54:52–16:03:18 UTC,506s,
exit0/zero warnings, /tmp/pts-rk-combinatory-agda.VPCEmO. Every live module
occurs in the fresh log and equals its copied source. CHECK-SOURCES.sh passes:
all103 other preceding Agda bodies, unchanged Everything,153 HEAD-original
Agda/Rocq/MM0/Dune bodies, original safe driver and eleven prior code tests
are preserved. The five prior coherence laws remain checked, with the opaque
adapter distinction above. No proof escape is present.

Final source manifests, fresh-closure/source-preservation gates, authored-source
whitespace and every archived shell driver's syntax check PASS (FINAL.sh exit0).
The acceptance logs, excerpts and exact final sources are archived without
compiler caches. Shared handoff files are excluded from the scoped source
manifest because unrelated developments continue updating them concurrently.

Final ordinary examples08/core443 PASS15:54:50–15:56:20,90s, zero warnings.
The fresh aggregate uses no prior interfaces and independently checks everything.
The earlier aggregate /tmp/pts-rk-combinatory-agda.Uha34h was manually stopped
to restart with the final pointwise tests: started15:47:32, exit143 recorded
15:54:25 (exit-file timestamp). It had not reached the contextual examples.
ARCHIVE-STOPPED.sh preserves this unfinished run separately, with no invented
successful finish time and no claim of a compiler type error.

Exact commands from the repository root:

```sh
AGDA_BIN=/tmp/pts-rk-agda-2.8.0.MvVO53/agda CUBICAL_DIR=/tmp/pts-rk-agda-2.8.0.MvVO53/cubical bash theories/CombinatoryLogic-rk/check-agda.sh
bash theories/CombinatoryLogic-rk/build-note.sh
swift docs/direct-r-handoff/verification/combinatory-contextual-actions-2026-10-25/inspect.swift theories/CombinatoryLogic-rk/CombinatoryPTS-rk.pdf /tmp/pts-rk-combinatory-note.qCz1yE/inspection
shasum -a 256 -c /tmp/pts-rk-combinatory-note.qCz1yE/agda-source-sha256.txt
bash docs/direct-r-handoff/verification/combinatory-contextual-actions-2026-10-25/examples/ARCHIVE.sh
bash docs/direct-r-handoff/verification/combinatory-contextual-actions-2026-10-25/ARCHIVE-STOPPED.sh
bash docs/direct-r-handoff/verification/combinatory-contextual-actions-2026-10-25/ARCHIVE.sh /tmp/pts-rk-combinatory-agda.VPCEmO /tmp/pts-rk-combinatory-note.qCz1yE
bash docs/direct-r-handoff/verification/combinatory-contextual-actions-2026-10-25/FINAL.sh /tmp/pts-rk-combinatory-agda.VPCEmO
bash docs/direct-r-handoff/verification/combinatory-contextual-actions-2026-10-25/HASH-ARCHIVE.sh
```

## Note acceptance

Final build/validation PASS15:54:54–15:55:09 UTC,15s, exit0,
/tmp/pts-rk-combinatory-note.qCz1yE. Inspection passes:30pages, complete
3-page MM0 appendix,72Rocq/83Agda proof badges,182links. All pages render;
13–14 visually reviewed (final14 is pixel-identical to the reviewed second
build). Introduction/future are byte-identical; all155 previous proof directives
are retained, none added/lost. Source words9497→9525 by wc (Swift9496→9524).
The new highlighted beta-snd-derived excerpt comes from the checked interpreter;
all note source hashes match the final frozen Agda sources. One inherited
underfull box at line463 remains; no overfull, missing-glyph, undefined-reference
or minted diagnostics occur.

Earlier successful builds /tmp/pts-rk-combinatory-note.hA6d1j and IgS5Sr are
archived under note-attempts with exact source manifests, excerpts, logs and PDF
hashes. They predate final test changes and are not final-source acceptance.
No compiler caches or rendered PNG caches are included in the proof archive.

## Next exact proof gate (read-only design, not checked code)

Add source ty-comp with the original orientation
`subTy (subTy A σ) τ ≡ subTy A (comp σ τ)`. Composition needs one additional
ordinary compatibility field relating native type substitution to its compose;
the native instance is already M.ty-comp / F.pullTy-composition. Before the
mutual interpreter, combine Image.image-compose and Image.image-cong with that
compatibility law. Totality follows the native type-compose path between
nested/single image witnesses; functionality uses image-functional twice/once
and functional-prop along the same graph path. Recurse only on actual children,
never synthesized subTy/comp syntax. Term action, contextual decoding and the
logical constructors remain separate subsequent gates.
