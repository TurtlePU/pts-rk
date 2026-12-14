# Streamlined exposition and literal QIIRT integration — 25 October 2026

## Scope and baseline

User request: streamline CombinatoryPTS-rk.tex, preserving the introduction's
goals and future work, and proceed with full QIIRT integration. The paper is
streamlined; three integration gates are proved. Full QIIRT interpretation
remains open and is not claimed complete.

Root README/AGENTS, current STATE/DECISIONS/BUILD, development README, scoped
status/diff, Dune/toolchain and preceding logs were inspected. BASELINE.sh
retains the original note/PDF, protected sections, scoped diff/status and
prior manifest verification. HEAD is 0b1bba84aad6d1bb63383223a3fd94121342c626.
Prior and concurrent changes are preserved. No commit, push or index-writing
command was issued. Concurrent intent-to-add entries are not covered by an
empty cached-diff assertion; no whole-index stability claim is made.

## Accepted proofs

Three additive safe Cubical modules, 554 lines:

- NormalizedModelLiftLaw96 proves the exact literal fstS-id lift-as-pair and
  product-substitution laws for arbitrary valid pairing guards.
- NormalizedModelProductLaw168 derives opened-family application typing,
  application certificates and universe guards, then proves the exact
  literal decoded beta-P law for arbitrary valid certificates/guards.
  The public instance derives auxiliary premises from the ordinary domain
  guard and two P application certificates.
- UniverseQuotientInterpretation290 handles a genuine source El/univ path
  alongside identity/truncation in the minimal universe/decoding signature.
  hProp graphs have structurally constructed, contractible total fibres.
  Computed typing, decoding and path preservation are derived; the
  El-univ coherence equation computes by refl in the actual native model.

No target equation or interpretation totality is a hidden premise.
Independent read-only review checked these scopes and the streamlined
finite-model exposition. It restored explicit N>=5,D>=3 assumptions,
the concrete label alphabet, internal equality and selector notation.

Source contexts/general substitutions, remaining logical constructors/paths,
S classifier agreement, source adequacy/reflection, directly binder-free
normalization, whole-record judgmental beta, Church realization and uniform
internal soundness remain open. Exact native operation laws do not supply
the source recursor.

## Individual compiler evidence

Pinned Agda 2.8.0-3d04bac and Cubical v0.9,
b150186d2544e7efeddd31e5d14a8b9ecbb100f7. All invocations copy sources and
isolate configuration/data; --safe --no-default-libraries throughout,
--ignore-interfaces for final fresh acceptance.

- [Quotient](quotient/COMMANDS.md): five attempts; final fresh05 PASS
  12:25:40–12:29:07 UTC, 207 seconds, exit0/zero warnings.
- [Product](product/COMMANDS.md): fifteen attempts; final fresh15 PASS
  12:33:54–12:37:58 UTC, 244 seconds, exit0/zero warnings.
- [Lifting](lifting/COMMANDS.md): fourteen attempts; final fresh14 PASS
  12:36:48–12:40:19 UTC, 211 seconds, exit0/zero warnings.

All 34 attempts, including compiler errors and deliberate resource stops,
retain exact commands, snapshots, times, statuses and raw logs.
A stopped optional extra adapter or naturality probe is neither an accepted
proof nor a demonstrated mathematical obstruction.

## Combined acceptance commands

Run from the repository root:

```sh
AGDA_BIN=/tmp/pts-rk-agda-2.8.0.MvVO53/agda CUBICAL_DIR=/tmp/pts-rk-agda-2.8.0.MvVO53/cubical bash theories/CombinatoryLogic-rk/check-agda.sh
bash theories/CombinatoryLogic-rk/build-note.sh
swift docs/direct-r-handoff/verification/combinatory-integration-2026-10-25/inspect.swift theories/CombinatoryLogic-rk/CombinatoryPTS-rk.pdf /tmp/pts-rk-combinatory-note.gKdGAw/inspection
shasum -a 256 -c /tmp/pts-rk-combinatory-note.gKdGAw/agda-source-sha256.txt
bash docs/direct-r-handoff/verification/combinatory-integration-2026-10-25/CHECK-SOURCES.sh /tmp/pts-rk-combinatory-agda.fwZHwv
bash docs/direct-r-handoff/verification/combinatory-integration-2026-10-25/ARCHIVE.sh /tmp/pts-rk-combinatory-agda.fwZHwv /tmp/pts-rk-combinatory-note.gKdGAw
bash docs/direct-r-handoff/verification/combinatory-integration-2026-10-25/FINAL.sh /tmp/pts-rk-combinatory-agda.fwZHwv
bash docs/direct-r-handoff/verification/combinatory-integration-2026-10-25/HASH-ARCHIVE.sh
```

All three owners froze their accepted sources before aggregate checking.
Fresh 101-module aggregate PASS12:51:43–12:58:01 UTC (378 seconds), exit0,
zero warnings. Every live module appears in the log and matches its checked
copy; all 97 preceding Agda bodies, 153 HEAD-original Agda/Rocq/MM0/Dune
sources and the safe-check driver remain unchanged. Everything adds three
imports. No Rocq/MM0/full-repository CI or new Rocq assumption report is
claimed for this Agda/prose continuation.

## Manuscript acceptance and diagnostics

The note decreases from2646 to1791 lines,15961 to9326 whitespace words
(wc -w), and46 to30 PDF pages. Swift whitespace splitting gives15960 to9325;
the one-word discrepancy is tokenizer-specific. Introduction and future work
are byte-identical. All147 preceding proof directives remain; three are added.
The main reduction consolidates the QIIRT and finite-model exposition and
removes repetitive module inventories, without removing the boundaries.

Final build/validation PASS12:54:54–12:55:09 UTC, exit0, scratch
/tmp/pts-rk-combinatory-note.gKdGAw. Inspection exit0:30 pages,72 Rocq/78 Agda
badges,177links, complete3-page MM0 appendix, all pages rendered, targets
exist, protected sections and proof counts verified. Final pages13/17/22/23
visually reviewed;9/12 reviewed before the last sentence shortening.
The universe-quotient excerpt is actual source with Pygments highlighting.
The entire note Agda-source manifest matches the frozen live files.
No raw TeX math, missing glyphs/references, overfull boxes or minted fallback
is accepted. Final source hashes and scoped archive hashes are retained.

Earlier runs are preserved:

1. /tmp/pts-rk-combinatory-note.BrgEPE, started12:52:22: LaTeX exit0,
   validation exit1. Three overfull displays: two accidental single trailing
   backslashes escaped Markdown newlines; the Horn proof display needed
   alignment. Exact source/logs are in note-attempt-01/. The old PDF was
   retained by the build driver.
2. /tmp/pts-rk-combinatory-note.rjC2wK,12:53:16–12:53:31: build/validation
   exit0; inspection passes30pages/same counts. Superseded only to remove a
   one-line spill of the QIIRT boundary paragraph. Exact source/logs retained
   in note-attempt-02/.
3. The first inspection script exited133 because it mistakenly expected
   selectable text in the vector Rocq badges. Source/raw diagnostic retained
   in inspection-attempt-01/. The corrected script still requires all72
   Rocq links, all78 selectable Agda badges, all targets and preserved proof
   directives. No proof/build gate was weakened.

The first final audit exited2 after successful source/closure checks because
its whitespace target included immutable baseline diffs and raw command
records: printf '%q ' leaves a final space. Its exact script/log are in
final-audit-attempt-01/.
The audit now checks authored sources/prose/scripts, not diagnostic payloads;
the latter remain byte-identical and covered by the archive manifest.

The new baseline snapshot contains a Dune file for evidence only. The
sibling exclusion file, added by concurrent self-interpreter work, prevents
duplicate theory discovery without changing that archived file.

## First remaining obligation

Build the literal source's mutual displayed interpreter for contexts,
substitutions, types and terms. Test truncated relational-image graphs for
substitution so graph typing can reuse the subject's graph witness instead
of recursively interpreting its synthesized type. Derive pairing guards
from graph typing/functionality. Source setCon transport and termination
of the full mutual block remain to be checked. Then cover remaining
logical/path clauses and S classifier; prove adequacy/reflection separately.
The proposal is explained in quotient/COMMANDS.md and DECISIONS.md.
Re-run the exact fresh aggregate command after the next additive proof.
