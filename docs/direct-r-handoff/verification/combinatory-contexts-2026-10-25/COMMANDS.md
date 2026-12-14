# Contextual QIIRT integration — 25 October 2026

## Scope and baseline

User request: continue QIIRT integration. Four additive safe Cubical modules
advance the source interpreter; **full QIIRT interpretation is not complete**.
The note is updated without changing its introductory goals or future work.

Root/development READMEs, current STATE/DECISIONS/BUILD, scoped status/diff,
Dune/toolchain and preceding logs were inspected. BASELINE.sh preserves the
pre-turn note/PDF/prose, original Agda hashes and prior final-manifest check.
HEAD is 0b1bba84aad6d1bb63383223a3fd94121342c626. Prior/concurrent changes,
including independent self-interpreter progress, remain intact. A shared
DECISIONS patch failed cleanly after a concurrent prepend; the new live header
was reread and the additive patch reapplied without replacing that entry.
No commit, push, reset or index-writing command was issued. Concurrent
intent-to-add entries are not a whole-index stability assertion.

## Accepted mathematical scope

Four new modules, 646 lines:

- DisplayedImages80: truncated relational images; identity/composition and
  congruence; preservation of totality/functionality and contractible fibres.
- ContextualGraphInterpretation310: independent generated Con/Sub/Ty/Tm,
  dependent context extension, general substitution, guarded pairing,
  projections, universes/decoding, U-sub and set truncation. Mutual source
  recursion constructs graph totality, functionality and contractible fibres.
  Native pairing/decoding guards follow from graph typing. The public
  type-preservation theorem equates the complete computed ranked types;
  substitution-preservation is refl. The native normal model is the actual
  target, not an assumed interpretation or a replacement original judgment.
- ContextualGraphExamples80: eleven refl equations cover genuine nonidentity
  closed substitution, dependent context declarations/variable computed
  types, decoding and dependent pairing.
- NormalizedModelClassifierCodes176: variable/weakening and normal
  application codes, literal arbitrary-guard paired-lift code laws, and
  the first derived annotation guard of the dependent S telescope.

The contextual source includes only U-sub and truncation among its quotient
equations. Category/comprehension, type/term action equations and decoding
paths are still missing there. Prior fixed-context El/univ and identity
quotient modules do not supply these clauses automatically. Products,
application, full literal S classifier, source adequacy/reflection, directly
binder-free normalization, whole-record judgmental beta, Church realization
and uniform internal soundness remain open. No unsafe pragmas, postulates,
holes, changed original rules or assumed interpreter totality are added.

Read-only independent review checked the graph-image/pair-guard dependency
argument and proposed the stronger dependent-variable computation tests.

## Individual compiler evidence

Pinned Agda2.8.0-3d04bac and Cubicalv0.9 at
b150186d2544e7efeddd31e5d14a8b9ecbb100f7. Copied source, isolated compiler
configuration/data, --safe --no-default-libraries throughout; final fresh
checks add --ignore-interfaces.

- [Image lemmas](context-laws/COMMANDS.md): three attempts; fresh03 PASS
  13:19:42–13:20:00 UTC, 18 seconds, exit0/zero warnings.
- [Contextual interpreter](interpretation/COMMANDS.md): sixteen attempts;
  fresh16 PASS13:57:38–14:01:37 UTC, 239 seconds, exit0/zero warnings.
  Attempts01–08 failed termination on synthesized-source motives; replacing
  them by child graph witnesses and native Sigma paths removed the cycles.
  Attempts09–10 exposed explicit-argument metas, then11 passed. Broader
  category/type-equation extensions12–14 were stopped during elaboration,
  not accepted or reported impossible. Core plus preservation passed15.
- [Classifier codes](s-classifier/COMMANDS.md): twenty attempts; fresh20
  PASS13:43:44–13:47:58 UTC, 254 seconds, exit0/zero warnings. The complete
  S template failed to finish within sampled 120-second limits; only the
  accepted code lemmas and first guard are in the live source.
- [Examples](examples/COMMANDS.md): four attempts; final incremental04
  PASS13:47:52–13:48:14 UTC, 22 seconds. The complete fresh aggregate checks
  the same examples against the final contextual source.

All43 attempts retain tested sources, commands, diagnostics and available
statuses. Two wrapper instrumentation failures (context12 and classifier19)
are explicitly documented: their drivers were edited while shells waited.
Unknown compiler exit/end values are not reconstructed or called success.
Independent fresh16/20 provide final acceptance. Contextual archived command
records normalize only trailing separator spaces, as documented there;
argument tokens and compiler/source payloads are unchanged. No caches are
part of the evidence archive.

## Combined verification commands

Run from the repository root:

```sh
AGDA_BIN=/tmp/pts-rk-agda-2.8.0.MvVO53/agda CUBICAL_DIR=/tmp/pts-rk-agda-2.8.0.MvVO53/cubical bash theories/CombinatoryLogic-rk/check-agda.sh
bash theories/CombinatoryLogic-rk/build-note.sh
swift docs/direct-r-handoff/verification/combinatory-contexts-2026-10-25/inspect.swift theories/CombinatoryLogic-rk/CombinatoryPTS-rk.pdf /tmp/pts-rk-combinatory-note.OfOo45/inspection
shasum -a 256 -c /tmp/pts-rk-combinatory-note.OfOo45/agda-source-sha256.txt
bash docs/direct-r-handoff/verification/combinatory-contexts-2026-10-25/CHECK-SOURCES.sh /tmp/pts-rk-combinatory-agda.PiJi5I
bash docs/direct-r-handoff/verification/combinatory-contexts-2026-10-25/examples/ARCHIVE.sh
bash docs/direct-r-handoff/verification/combinatory-contexts-2026-10-25/ARCHIVE.sh /tmp/pts-rk-combinatory-agda.PiJi5I /tmp/pts-rk-combinatory-note.OfOo45
bash docs/direct-r-handoff/verification/combinatory-contexts-2026-10-25/FINAL.sh /tmp/pts-rk-combinatory-agda.PiJi5I
bash docs/direct-r-handoff/verification/combinatory-contexts-2026-10-25/HASH-ARCHIVE.sh
```

The original check driver is unchanged. No Rocq/MM0/full-repository CI rerun
or new Rocq assumption report is claimed for this additive Agda continuation.

Fresh105-module aggregate PASS13:58:06–14:04:56 UTC,410 seconds, exit0,
zero warnings, scratch /tmp/pts-rk-combinatory-agda.PiJi5I. Every live module
occurs in its fresh checking log and matches the copied source. All100
preceding Agda bodies,153 HEAD-original Agda/Rocq/MM0/Dune sources and the
original driver are preserved; Everything adds four imports only.

## Note acceptance and diagnostics

Final build/validation PASS13:59:08–13:59:23 UTC, exit0, scratch
/tmp/pts-rk-combinatory-note.OfOo45. Inspection passes:30 pages, complete
3-page MM0 appendix,72Rocq/82Agda badges,181links; every page renders, proof
targets exist, and the actual new preservation excerpt is highlighted.
Pages13–14 were visually inspected. Whole introduction/future-work sections
are byte-identical; all150 preceding proof directives remain, four are added.
Source whitespace count is9326→9441 (wc -w; Swift reports9325→9440).
The whole note Agda-source manifest matches the frozen live sources.

Provisional build01 (/tmp/pts-rk-combinatory-note.HEfs05) failed with latexmk
exit12: the preamble does not define llbracket. The relational-image display
now uses a defined interpreted-substitution hat notation. Exact source/logs
are retained; the build driver preserved the previous PDF on failure.
Provisional02 (/tmp/pts-rk-combinatory-note.0RJutk) built/validated with exit0;
it was superseded to state the contextual quotient boundary precisely and
use the final frozen excerpt. Its generated Markdown-to-TeX, extracted code,
logs and source manifest are retained. An archival cp first requested a
nonexistent .md glob (exit1); inspecting the actual generated .md.tex filename
and copying it succeeded. Final acceptance does not use either draft.

The first final audit passed every source/closure check, then exited2 on
an extra blank line at EOF in inspect.swift. Its exact script/log/inspection
source are retained in final-audit-attempt-01/. Removing that blank line
changes no inspection gate; the complete final audit is rerun afterwards.
The rerun exits0: final manifests, fresh-closure/source preservation,
authored-source whitespace and all evidence shell-syntax gates pass.

## First remaining obligation

Isolate and compile one contextual source quotient law at a time, beginning
with identity/terminal substitution and type identity. The exact stopped
category/typing-law candidates are in interpretation/. Consider factoring
the recursor over a separately realized semantic-law interface to avoid
unfolding large native normalizer records during elaboration, without adding
an interpretation or totality premise. For El-sub and application spines,
retain the accepted structural dependency discipline: never recurse on a
constructed subTm/run-spine source term. Then integrate logical constructors,
finish the literal S classifier and establish source adequacy/reflection.
Re-run the exact fresh aggregate command after the next proof change.
