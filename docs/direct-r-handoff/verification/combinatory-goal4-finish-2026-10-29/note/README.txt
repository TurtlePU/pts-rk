Note streamlining, 29 October 2026

Authorized scope: CombinatoryPTS-rk.tex, build-note.sh, CombinatoryPTS-rk.pdf,
and this evidence directory. No proof-source, README, handoff or build-checker
changes were made by this worker. Existing dirty work was preserved.

Removed the entire Exact/TyExact exposition and extraction hook; Exact.agda
and its Everything import remain. Removed local-finite-satisfiability,
singleton ground-model, signed-diagram, exhaustive search and degenerate
model detours, including the Future-work LFS/collapse requirement. Retained
finite-model impossibility results and the specified consistency sentence.
Consolidated production Church choice/table/extraction around exact
PTSFragments enumerations, with separate raw-machine/certificate and guarded
Horn contracts. Removed the obsolete ChurchFinite listing and three long
supporting normal-form listings; their proof results remain summarized.

Six-goal introduction, Hilbert/current Goal4 section, first two presentations,
references and full MM0 source appendix are byte-identical to the starting
note sections. Goal4 open status was not promoted. See preservation.json.

Build: python3 run-build.py invokes the existing bash build-note.sh with only
TEXMFVAR=. TEXMFCACHE=. environment overrides. latexmk/lualatex/minted checks
are unchanged. Exit0, 28.094s; build directory /tmp/pts-rk-combinatory-note.UZ3CsW.
The original build and TeX validation logs/versions/source hashes are in build/.

PDF:31 pages; all pages rendered; 62 Rocq proof links +201 Agda proof badges;
289 links total; every local file link resolves; three-page MM0 appendix intact.
Visual review covers pages17–27. No missing-character, overflow, undefined-
reference or minted warning/error matched the existing validation checks.
The first inspection attempt failed only because Rocq badges use artwork,
not text; its exact failure/count is retained in inspection-attempt01.json.
The corrected inspection checks actual .v link multiplicities and passed.

Source shrank2244→2031 lines. Proof badges276→263 (removed exposition links).
No kernel check was run for this documentation-only change. Final note source,
build script and PDF are archived here with before snapshots, scoped diffs,
commands, timestamps and hashes. No commit/staging/push was performed.
