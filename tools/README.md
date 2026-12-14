# Build and CI tools

Run these scripts from the repository root. None requires GitHub CLI.

| Script | Purpose |
| --- | --- |
| `check-local-ci.sh` | Select the dedicated local opam switch, validate the workflow with actionlint, run the complete CI driver |
| `ci-check-direct-r.sh` | Build an isolated pristine upstream snapshot, then normalization, arithmetic, and set-model modules; stop at the first failure |
| `check-direct-r.sh` | Smaller functional smoke check in an already activated Rocq/Equations environment; not the complete audit |
| `check-rocq-dev.sh` | Pinned-toolchain incremental feedback for explicit Rocq targets, with reusable objects and compact timed logs; not fresh acceptance |
| `check-agda-dev.sh` | Bounded incremental safe Agda feedback with reusable interfaces, progress and deduplicated source evidence; not fresh acceptance |
| `build-markdown-paper.sh` | Fresh LuaLaTeX/Biber paper build, source/rendered checks, copy successful review PDF |
| `build-development-docs.sh` | Fresh LuaLaTeX builds of all five finished-development expositions; publish PDFs only after all pass reference, glyph and overflow checks |
| `package-arxiv.py` | Rebuild paper, export pre-rendered XeLaTeX source and frozen minted cache, verify clean no-shell build, create minimal submission ZIP |
| `check-markdown-paper.py` | Compare Markdown/traditional paper body and ordered mathematics; optionally inspect parser output |
| `check-markdown-class.sh` | Compile five date/author-layout metadata regression fixtures using the local class/runtime |
| `grazie-paper.py` | Local Grazie Oxford spelling report and sentence-aware 50-column prose reflow; see [setup and limits](grazie/README.md) |

See [DirectR-CI.md](../docs/DirectR-CI.md) for pinned versions and setup.
The script names and `DIRECT_R_*` environment variables are retained for
compatibility although the complete driver now covers all developments.

```sh
bash tools/check-local-ci.sh
# In an already activated opam switch:
opam exec -- bash tools/ci-check-direct-r.sh
bash tools/check-direct-r.sh
```

`DIRECT_R_LOG_DIR` selects the diagnostic directory; the local wrapper defaults
to ignored `_build/local-ci-logs/`. `DIRECT_R_JOBS` controls Dune concurrency
(default 2), and `DIRECT_R_STAGE_SECONDS` sets each stage's diagnostic timeout
(default 1200). The full driver also accepts `DIRECT_R_BASELINE_REF`, defaulting
to the documented original kernel commit.

Logs include commands' compiler output, stage exit codes, tool versions,
resolved opam packages, and Dune logs. Timeouts and interrupted runs remain
failures. Fresh assumption output requires fresh compilation, not a cached
target. The wrapper validates workflow syntax but does not emulate GitHub
setup, checkout, or artifact upload actions.

For the edit/check loop, reuse one Dune directory rather than rebuilding all
dependencies after every tactic change:

```sh
bash tools/check-rocq-dev.sh theories/self_interpreter/OuterIdentityInterpretation.vo
```

`PTSRK_DEV_BUILD_DIR` selects the absolute reusable build directory (default
`_build/rocq-dev`); `PTSRK_DEV_LOG_DIR` selects compact per-run logs (default
`_build/rocq-dev-logs`). The existing local-toolchain, jobs and timeout settings
above apply. Dune tracks dependency changes; no `.vo` files are copied by hand.
Final acceptance still uses a fresh build and the required pristine comparison
and kernel/assumption checks. This helper does not replace those checks.
Run `bash tools/tests/check-rocq-dev.sh` for its real-tool smoke tests,
including cached reuse, failure propagation and unsafe-path rejection.

For the combinatory Agda development:

```sh
AGDA_BIN=/path/to/agda CUBICAL_DIR=/path/to/cubical \
  bash tools/check-agda-dev.sh ContextualGraphExamples.agda
```

The pinned compiler/Cubical checkout is required. `PTSRK_AGDA_DEV_DIR`
selects the reusable cache (default `_build/agda-dev`);
`PTSRK_AGDA_SECONDS` bounds a run (default 180 seconds), and
`PTSRK_AGDA_HEARTBEAT` controls progress messages (default 20, maximum 30).
The heap limit is 3GiB. Separate workers must use separate cache directories;
concurrent use of one cache is rejected. Python 3 supervises timeout and
interruption, records monotonic elapsed time and streams compiler output.
An empty cache for a large target may need `PTSRK_AGDA_SECONDS=900` once;
then return to the 180-second edit/check limit. This initial dependency build
is not a replacement for fresh final acceptance.
Command launch and completion are recorded; callers should separately record
when they retrieve the result. A missing completion record is not success.

Unchanged sources/interfaces are reused; source and helper snapshots are
stored once per content version, with small per-run logs. Source changes
during a run invalidate its result. This is incremental feedback only:
final acceptance still uses the unchanged
[fresh checker](../theories/CombinatoryLogic-rk/check-agda.sh).
Run `bash tools/tests/check-agda-dev.sh` with the same toolchain variables
for cache, invalidation, failure, timeout, interruption and real-module tests.
