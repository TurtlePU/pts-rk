# Combinatory natural-model integration — 24 October 2026

## Scope and authorities

Baseline HEAD: `0b1bba84aad6d1bb63383223a3fd94121342c626`. The combinatory
subtree was clean at the start. Other developments and shared handoff files
contain concurrent user work; preserve them. No commit, push, reset or
cleanup was performed. This continuation resumes the previously planned
natural-model/normal-interface obligations; it does not complete all six goals.

Four new modules, 963 lines, registered additively in Everything:

- NativeCombinators (308): exact K/P/S native realizations, declared types,
  original typing/sorting, normality, saturated forward beta laws and native
  S telescope guards. Final fresh attempt07: 05:41:05–05:41:50 UTC, exit0.
- NormalizedContextAdequacy (307): decode-injective, con-discrete/con-isSet,
  normal-context-iso, normalize-context, context-forward/backward and
  context-normal-iso. Final fresh attempt06: 05:44:31–05:45:19, exit0.
- CombinatoryApplication (106): mapAp/mapAp-type, app-natural, and canonical
  application reindexing identity/composition. Final fresh attempt06:
  05:42:29–05:42:50, exit0. SCanonical's annotation guards already existed.
- NormalizedNaturalModel (242): full rank-and-type fibre-iso, type-sub,
  type/term action laws, guarded El and typed normal app, three universe-code
  refl tests. Final fresh attempt24: 06:08:48–06:12:04, exit0. A redundant
  category-associativity alias was omitted after slow elaboration; the
  underlying proved S.associative remains unchanged.

All four final worker checks have zero warnings. Exact attempts and caveats:
[atoms](atoms/COMMANDS.md), [contexts](contexts/COMMANDS.md),
[application](application/COMMANDS.md), [model](model/COMMANDS.md).
There are 43 recorded worker attempts in total, including prefix-only probes,
interrupted runs and driver failures. Those are not full-source successes.
All logs/commands/source snapshots are byte-exact. Model03 failed before
compiler invocation; model06's interrupted shell later failed in its driver;
application05 likewise has an explicit invalid-driver record. None supplies
positive verification evidence. The final successes and fresh aggregate do.

## Fresh aggregate

```
AGDA_BIN=/tmp/pts-rk-agda-2.8.0.MvVO53/agda CUBICAL_DIR=/tmp/pts-rk-agda-2.8.0.MvVO53/cubical bash theories/CombinatoryLogic-rk/check-agda.sh
bash docs/direct-r-handoff/verification/combinatory-natural-integration-2026-10-24/CHECK-SOURCES.sh /tmp/pts-rk-combinatory-agda.UFoWrt
```

PASS: 06:09:17–06:12:54 UTC, 217 seconds, exit0, zero warnings.
Agda 2.8.0-3d04bac; Cubical v0.9 commit
`b150186d2544e7efeddd31e5d14a8b9ecbb100f7`, source checkout checked clean.
Copied sources and isolated config/data; --safe --no-default-libraries
--ignore-interfaces, with Cubical mode from source pragmas only.
Every one of the 83 live Agda modules occurs in the fresh checked closure
and byte-matches its copy. Sources remained stable throughout checking.

CHECK-SOURCES.sh exit0: all 153 original proof/configuration sources match
the baseline (78 Agda excluding Everything, 73 Rocq, MM0 and Dune); the
fresh-check driver also matches. The four new modules contain no proof
escapes. Original annotations, typing rules and conversion are unchanged.
No fresh Rocq/MM0/kernel/full-repository CI run is claimed by this checkpoint.
The unchanged Rocq evidence remains in the preceding ledgers.

Raw output and exact compiler invocation/versions/manifests: aggregate/ and
aggregate-driver.log. No copied dependency trees or interfaces are archived.

## Paper and PDF

```
bash theories/CombinatoryLogic-rk/build-note.sh
swift docs/direct-r-handoff/verification/combinatory-natural-integration-2026-10-24/inspect.swift theories/CombinatoryLogic-rk/CombinatoryPTS-rk.pdf /tmp/pts-rk-combinatory-note.phILEn/inspection
```

Final build/validation exit0, 06:10:49–06:11:05 UTC. Final inspection exit0:
43 nonempty pages, three-page complete MM0 appendix, 72 Rocq / 60 Agda proof
badges, 177 links; every linked proof exists. All pages rendered. Final
pages3/17/18 were visually reviewed. Pages10/43 were reviewed in the preceding
layout build, whose unchanged parts carry over. Pygments highlighting,
section order and required new content pass. The last edit shortened an
interface caveat to keep its proof badge on the same page.

note/ contains final source/build-driver snapshots, extracted new snippets,
logs, versions and inspection text/links. Final source/PDF/proof hashes are
in final-sources.sha256. note-preflight/ and note-layout/ retain the preceding
successful builds and inspections, not authorities for the final source.
No raster render cache, duplicated PDF or TeX compilation cache is archived.

## Final gates and boundary

Authored source/prose whitespace checks pass. A wider `git diff --check`
including raw evidence returned exit2 for literal trailing command/TeX-log
whitespace and blank final lines. Those logs were intentionally NOT rewritten;
do not report a clean all-artifact whitespace gate. No CI rule was weakened.
Worker archive manifests and the final archive manifest verify; no .agdai,
render PNG or compiled cache is included. Changes remain uncommitted.

These results are components of the native interpretation, not its mutual
recursor. General logical beta guards, arbitrary Ap-certificate coherence,
literal QIIRT path preservation and dependent source completeness/equality
correspondence remain open. Native normalizers still use annotated binders;
neither the direct dependent binder-free normal IIRT nor whole-record
judgmental beta equality, Church realization, uniform internal soundness or
full-presentation economy is established here. First next task: assemble the
literal constructor/path interpretation using these verified components.
