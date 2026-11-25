# Normal-model equations and displayed interpretation — 25 October 2026

## Scope and baseline

Four additive safe Cubical modules contain 639 lines:
NormalizedModelApplication (66), NormalizedModelLifting (78),
NormalizedModelBeta (308), IdentitySubstitutionInterpretation (187).
Everything adds four imports. Earlier uncommitted work and all original
typing rules are preserved. HEAD is
0b1bba84aad6d1bb63383223a3fd94121342c626; no commit, push or index write.

The preceding S-integration final-source manifest passed before edits.
Baseline inspection is in /tmp/pts-rk-model-laws-baseline.ZUMT5A;
baseline/prior-manifest.log retains the checksum result. Its recorded index
diff was empty. README, live STATE/DECISIONS/BUILD, source diffs, Dune files,
toolchain and preceding attempt logs were inspected first. No interrupted
Agda/Dune process remained at the start of this continuation.

## Checked mathematics and exact boundary

Application's computed result equals the literal singleton-substitution
formula for any valid primitive argument guard. Lift equals pairing of
projection-composition and the fresh variable, with product naturality in
that form. The final fstS-id adapter is not in the accepted source.

Original typing derives semantic application certificates. A fold over
application trees with semantic normal leaves preserves the original type,
is witness-independent and respects annotated beta. K/S hold for arbitrary
valid semantic certificates without result-equality guards. P constructs its
source typing, result universe guard and decoded product equation from an
ordinary domain/family; its exact common-interface ElApp adapter is open.

The displayed interpretation proves totality/functionality and computed-type
compatibility, instantiated by the actual native model. Its source has only
universe/decoding and identity-substitution point constructors: no contexts,
general substitutions, products, application or quotient paths. It is not
the literal QIIRT recursor, completeness/reflection, whole-record judgmental
beta, a new binder-free normalizer, Church realization or internal soundness.
An independent read-only proof/prose review found no hidden result premise
or stronger claim. Kernel acceptance is recorded separately below.

## Worker checks

Pinned Agda 2.8.0-3d04bac and Cubical v0.9 commit
b150186d2544e7efeddd31e5d14a8b9ecbb100f7. Every attempt uses copied sources,
isolated data/configuration and --safe --no-default-libraries. Final fresh
checks add --ignore-interfaces. No unsafe flags or new postulates occur.

- [Application](application/COMMANDS.md): three checks, including the
  final comment-only correction. Exact command, source, start/end and exit
  records are in each attempt directory.
- [Lifting](lifting/COMMANDS.md): all native/common/literal-interface
  attempts, including failures and deliberate slow-elaboration interruptions.
  Only the accepted projection-pair theorem and Pi-sub-pair are public.
- [Beta](beta/COMMANDS.md): eight attempts, including the genuine name-clash
  error and both fresh successes; final source is attempt08.
- [Graph](graph/COMMANDS.md): seven attempts, including heap exhaustion,
  unsupported indexed matching, and a deliberate slow-elaboration stop;
  final displayed-family source is fresh attempt07.

## Combined acceptance commands

Run from the repository root:

```sh
AGDA_BIN=/tmp/pts-rk-agda-2.8.0.MvVO53/agda CUBICAL_DIR=/tmp/pts-rk-agda-2.8.0.MvVO53/cubical bash theories/CombinatoryLogic-rk/check-agda.sh
bash theories/CombinatoryLogic-rk/build-note.sh
swift docs/direct-r-handoff/verification/combinatory-model-laws-2026-10-25/inspect.swift theories/CombinatoryLogic-rk/CombinatoryPTS-rk.pdf /tmp/pts-rk-combinatory-note.r6BZqY/inspection
bash docs/direct-r-handoff/verification/combinatory-model-laws-2026-10-25/CHECK-SOURCES.sh /tmp/pts-rk-combinatory-agda.jlPWHp
bash docs/direct-r-handoff/verification/combinatory-model-laws-2026-10-25/ARCHIVE.sh /tmp/pts-rk-combinatory-agda.jlPWHp /tmp/pts-rk-combinatory-note.r6BZqY
bash docs/direct-r-handoff/verification/combinatory-model-laws-2026-10-25/FINAL.sh
bash docs/direct-r-handoff/verification/combinatory-model-laws-2026-10-25/HASH-ARCHIVE.sh
```

Final aggregate scratch: /tmp/pts-rk-combinatory-agda.jlPWHp.
Final note scratch: /tmp/pts-rk-combinatory-note.r6BZqY.
Fresh 94-module aggregate PASS 11:18:57–11:24:53 UTC (356s), exit 0/zero warnings.
Note build/validation PASS 11:18:57–11:19:14 UTC; inspection exit 0:
45 pages, full 3-page MM0 appendix, 72 Rocq/71 Agda badges, 188 links.
Every page rendered; final pages 19/20 visually reviewed. The note's complete
Agda source manifest matches the frozen live sources. Source audit exit 0
confirms the original/preceding-body and complete fresh-closure comparisons.
Their exact expanded commands, timestamps and numeric exit codes are retained
under aggregate/ and note/. The source audit compares all 89 preceding Agda
bodies, all 153 HEAD-original Agda/Rocq/MM0/Dune sources, the unchanged fresh
driver, and every live module against the fresh 94-module checked closure.
The PDF inspection checks section order, linked proof sources, every rendered
badge, the complete at-most-three-page MM0 appendix, and rendering of all
pages. Final source hashes include the paper, PDF and all Agda modules.

An earlier aggregate at /tmp/pts-rk-combinatory-agda.ZuujkU copied a reduced
71-line lift module just before the previously successful 78-line version
was recovered. It was deliberately terminated with SIGTERM to PID7107 after
resolving that exact executable/path. Exit143 and its frozen source are
retained in superseded-aggregate; this is not a compiler failure or acceptance.

Two earlier note builds (kXgG2p and 0xBd1S) succeeded but are superseded.
The first contained a provisional literal-lift statement, corrected before
acceptance; the second's Agda manifest preceded the final lift freeze.
Their raw build/validation records are retained. No complete frozen TeX
snapshot was taken for these draft builds; only the final source snapshot is
an acceptance artifact. The final note uses the accepted source and leaves
the exact literal adapter explicitly open. No Rocq, MM0 or full repository
CI rerun is claimed.
