# Source-indexed resource analysis — commands and evidence

Fresh focused acceptance PASS: 648 explicit declarations, all 648 closed; 822 total closed reports; 88 compiled/frozen/live source matches.
Build 1648s, recursive VM kernel 3294s, pristine build 3s/kernel 7s: all exit 0 and retrieved.
Complete recursive assumptions equal pristine 723cf2e: inherited dependent functional extensionality only, no new axioms or unsafe entries. All 806 other Rocq sources and all 1682 turn-baseline proof sources (including Agda) are unchanged. HEAD/index/staged diff are unchanged; no staging, commit or push.
Use [WORKING.md](WORKING.md) for the live boundary, not archived unfinished
statements. No commit, staging or push is authorized or performed.

## What is checked

The new development supplies independent six-rule Analysis/Arguments graphs
at fibreU12; actual C1 context and comparison operations; their standard
realizations and explicit carrier bridge; constructive native witnesses for
all external successful candidate analyses; a fullU13 graph→Can2(Eval) consumer;
and fullU12 fixed-erasure graph construction with fullU9 canonicality/validity
interfaces. Valid remainsU1. Successful analysis can have a false residual.

The general guard proves canonicality, not truth. Raw structural/scope failure
coverage is external; selected constants are quoted naturals and source scope
is a separate coindexed witness. Num/Succ guards on Down data do not imply
C1 generation. Fixed erasure constructs both endpoints, not inversion of
arbitrary analysis proofs. Native duplication/general resource substitution,
original-PTS resource adequacy and internal consistency remain open.

## Focused feedback

- [Root feedback](root-feedback/RESULT.md):21 attempts, retained failures and
  timeouts, exact target versions; original1682 proof hashes preserved.
- [Comparison constructors and standard realization](comparison-realization/).
- [External analysis beta](analysis-beta/) and [source scope](analysis-scope/).
- [Carrier/context/comparison and analysis guards](../combinatory-goal5-resource-integration-2026-10-30/).
- [Native constructors and erasure](../combinatory-goal5-execution-graph-2026-10-30/).

Whole reflective proofs exceeded180s. The final proofs factor typed open
programs through original substitution/application or checked named spines.
The existing target typing judgment and checking rules are unchanged. Lazy
head conversion has original beta soundness but showed no material comparison-
guard speedup. The complete finite comparison constructor tables each take
about500s; splitting pair/atom from pair/pair followed a900s combined timeout.
No proof rule, semantic premise or required check was weakened.

## Fresh acceptance

[Accepted machine-readable result](acceptance/final.json). Fresh focused acceptance PASS: 648 explicit declarations, all 648 closed; 822 total closed reports; 88 compiled/frozen/live source matches.
Build 1648s, recursive VM kernel 3294s, pristine build 3s/kernel 7s: all exit 0 and retrieved.
All required stages completed and were retrieved; no checker remains active.

Exact scripts are under `/tmp/pts-rk-resource-analysis-acceptance-20261030`.
The snapshot contains every source and Dune input from the live theories tree;
it excludes the unrelated archived duplicate Dune project. It freezes30 new
modules and648 explicit declarations (including constructors and schemes).
Commands:

```sh
bash /tmp/pts-rk-resource-analysis-acceptance-20261030/AUDIT.sh prepare --freeze-confirmed
bash /tmp/pts-rk-resource-analysis-acceptance-20261030/AUDIT.sh build
python3 /tmp/pts-rk-resource-analysis-acceptance-20261030/retrieve.py fresh
bash /tmp/pts-rk-resource-analysis-acceptance-20261030/AUDIT.sh kernel
python3 /tmp/pts-rk-resource-analysis-acceptance-20261030/retrieve.py kernel
bash /tmp/pts-rk-resource-analysis-acceptance-20261030/AUDIT.sh pristine
python3 /tmp/pts-rk-resource-analysis-acceptance-20261030/retrieve.py pristine-build pristine-kernel
bash /tmp/pts-rk-resource-analysis-acceptance-20261030/AUDIT.sh final
python3 /tmp/pts-rk-resource-analysis-acceptance-20261030/archive.py
```

Pristine build/kernel can run in parallel with the fresh build. Fresh build and
recursive VM kernel each have a measured3600s budget; pristine stages600s.
Every result must be retrieved before final comparison. Required acceptance
covers each explicit declaration, exact compiled/frozen/live hashes, previous
four-gate proofs, all1682 turn-baseline proof sources (including Agda),
HEAD/index/staged diff, and equality of the COMPLETE recursive assumption
inventory with pristine723cf2e. Full repository CI is not claimed.

Toolchain: Rocq9.2.0, Stdlib9.1.0, Equations1.3.2+9.2, OCaml4.14.2,
Dune3.23.1; pinned opam environment as in docs/DirectR-CI.md.

## Note/PDF

[Note audit](note/audit.json): wrapper build28.855s/exit0,32 pages rendered,
64 Rocq/207 Agda proof badges,303 links; pages27–28 visually checked. Required
TeX diagnostics are clean. The initial optional Python inspection failed with
missing fitz before reading the PDF; the repository's Swift/PDFKit inspection
passed. No unchanged Agda or MM0 proof build was rerun.

```sh
TEXMFVAR=. TEXMFCACHE=. bash theories/CombinatoryLogic-rk/build-note.sh
```
