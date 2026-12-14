# Verification and scope

Fresh acceptance passes for the separated-source-resource module and its
complete dependency closure: **7 explicit public declarations / 424 total
closed reports**, 146 canonical sources / 147 objects. Complete recursive VM
kernel checking has the exact fresh-pristine context summary: inherited
`Stdlib.Logic.FunctionalExtensionality.functional_extensionality_dep` only;
no unsafe guard, universe or positivity entries.

This is dependency-closure verification, not full repository CI. The unchanged
incremental driver uses an isolated source-only workspace because the working
tree contains pre-existing duplicate archived Dune packages. The acceptance
build uses a fresh absolute directory with no precompiled source objects.

## Commands and results

Run from `/Users/akuklev/air/pts-rk`:

```
python3 _build/consistency-stage1-20261113/feedback.py separated-01 PositiveNormalizationSeparatedResources
python3 _build/consistency-stage1-20261113/feedback.py separated-02 PositiveNormalizationSeparatedResources
python3 _build/consistency-reassessment-20261113/prepare-acceptance.py
python3 _build/consistency-reassessment-20261113/run-acceptance.py fresh
python3 _build/consistency-reassessment-20261113/run-acceptance.py kernel
python3 _build/consistency-reassessment-20261113/run-acceptance.py pristine-build
python3 _build/consistency-reassessment-20261113/run-acceptance.py pristine-kernel
```

The two focused attempts use `tools/check-rocq-dev.sh` with an exact-source,
hash-checked dependency cache and Rocq `-time`. The first fails at an unspecified
intermediate numerical bound; the second passes after making that bound
explicit. Neither uses a new axiom or an unsafe flag. Cached feedback is not
called a fresh assumption audit. No compiler timeout occurred.

Fresh stages: fresh: 3312.658436 s, exit 0; kernel: 2359.205018 s, exit 0; pristine-build: 3.300155 s, exit 0; pristine-kernel: 6.973650 s, exit 0. All actual stage completions were retrieved before
finalization. The [final record](acceptance/final.json), per-stage `.command.json`,
`.result.json`, `.tool-completion.json` and logs retain the exact arguments,
launch/completion/retrieval evidence and verified source hashes. The
[feedback index](feedback-index.json) retains both focused attempts. Canonical
source snapshots are deduplicated in [source-map.json](source-map.json).

Toolchain: Rocq 9.2, OCaml 4.14.2, Dune 3.23.1, Equations 1.3.2+9.2. The pristine
comparison uses revision `723cf2ec61c737ae82ba33d2e7db44f650122b0e`.

## Preserved state and document checks

All 2,455 prior proof files remain byte-for-byte unchanged; the single addition
gives 2,456. Dune has exactly its new registration. Original kernel, arithmetic
interpretations, set models, Agda and MM0 sources, the root driver and AGENTS.md
are unchanged. HEAD, index and staged diff remain unchanged; no staging,
commit or push occurred.

The note is rebuilt with the unchanged builder, using writable local TeX
caches. Its final 33-page PDF has 297 proof badges and all 309 local targets
verified. All old proof badges, future-work text and the complete three-page
MM0 appendix remain. [Document audit](note/audit.json) records visual review.
Earlier attempts retain a font-cache failure, a valid 34-page draft, and an
overfull-link validation failure while shortening that draft. Removing the
long footnote link gives the accepted 33-page result. No failed build replaced
the PDF; one inspection setup after a validation failure stopped before the
inspector ran. Remote links were not exhaustively checked.

The final documentation check passes, including 35 new local links and the
reverse patch check. Its first attempt resolved Agda badges relative to the
note rather than the declared `agda/` root. The corrected check reads the
existing formalization-root declarations; the failed script and receipt are
retained in `support/`. No badge or source path was changed to satisfy it.

## What this proves

The new theorem permits polynomial-height tower proof expansion under a
separately small subject bound and supplies large/small proof-number resource
comparisons. It is a standard Rocq theorem about the actual producer's recorded
resources and history, not an EA deduction, bit-runtime theorem or native
consistency inhabitant. The actual compiler/rank/work bounds and arithmetic
trace remain open. [Reassessment](REASSESSMENT.md) and [next work](NEXT.md)
state the revised route without marking stage 1 complete.
