# Conditional-observation verification

[Fresh acceptance](acceptance/final.json) and the separate
[all-prior-proof release](acceptance/release-final.json) pass. One additive
module has 27 closed public declarations (42 total assumption reports),
29 exact compiled source versions and 30 unchanged objects. The complete
recursive inventory equals fresh pristine 723cf2e: inherited dependent
functional extensionality only, no new axiom or unsafe entry. This is actual
dependency-closure acceptance, not full repository CI.

## Fresh stages and retrieval

| Stage | Seconds | Exit | Actual tool session |
| --- | ---: | ---: | ---: |
| Fresh source-only build | 58.450102 | 0 | 80312 |
| Complete recursive VM kernel check | 27.206842 | 0 | 93875 |
| Fresh pristine build | 3.137415 | 0 | 6509 |
| Complete pristine kernel check | 6.357567 | 0 | 43104 |

Every actual completed result was retrieved before its receipt was recorded.
[Tool observations](acceptance/tool-observations.json) distinguish retrieval
from process completion. All checker sessions are complete. Fresh/kernel
budgets remained 1,200 seconds each; pristine budgets remained 600 seconds.

The sealed runner used these exact stage commands:

```sh
python3 _build/resource-conditional-observation-20261107/audit-runner/run.py fresh
python3 _build/resource-conditional-observation-20261107/audit-runner/run.py pristine-build
python3 _build/resource-conditional-observation-20261107/audit-runner/run.py pristine-kernel
python3 _build/resource-conditional-observation-20261107/audit-runner/run.py kernel
```

Each stage's recorded argv includes the pinned opam environment, timeout and
actual Dune/Rocq command. Kernel stages waited for actual retrieval of their
respective builds. The fresh snapshot contained only sources; no warm object
entered it. The independent 27-item declaration inventory agrees with the
production parser, including definitions as well as the eight theorems.

The stronger release wrapper was then run exactly as authorized:

```sh
python3 _build/resource-conditional-observation-20261107/release.py finalize
python3 _build/resource-conditional-observation-20261107/release.py archive
```

It verifies every one of the 2,329 prior proof hashes, the sole exact promoted
candidate, current configuration and HEAD/index/staged state before and after
the unchanged generic final verifier. It requires that release result before
archive. No prior proof changed and no unexpected proof was added. The main
three-module acceptance archive remains byte-identical: 230 files including
its manifest, and 133 canonical references. [Preservation record](acceptance/main-archive-preservation.json).
No commit or push was performed.

The new archive verifies **118 artifacts and 49 canonical source references**.
[Actual archive retrieval](review/archive-tool-retrieval.json) records the
completed archive result separately. Manifest SHA256:
`befc42441ff90c5101be786a93bcf9413f11a23068da5c4ca535363f0ede230a`.
Final acceptance SHA256:
`841127be7fd40dfeb03e18e7227ca90aa9e70b7c5f85b4f42a94d006a6a6a28b`.

## Frozen source and registration

Candidate source SHA256:
`c5be631a16f520e4b7b8d77a67be0f9795c861c7c4d9b96aea6c36319f8f2ec7`.
Live Dune SHA256:
`7d509a16ff20d80fc619ca0fb5a7a66af7a35fdff4b35755e8ca56aa67155a20`.
Snapshot manifest SHA256:
`fc29847ea596ca1a3bab5494d76ccba94bd6d72a8626c69b71e013815cb195cf`.
Sealed runner manifest SHA256:
`eb60dddbe6102b5dbd18f3b08cd0cfcc13b7bc946a0bb49c0b62b2d533941b27`.

Promotion occurred only after the main gate was accepted and archived. It
applied the exact reviewed one-module Dune insertion and additive focused/
cumulative alias. Actual registered-source discovery found 29 sources in the
original PTSrk, Interpretation_of_R and PTSrk.SelfConsistency libraries.
Root independently checked all 35 snapshot files, 14 pristine files and the
zero-object/no-build state before authorizing compilation.
[Prelaunch readiness](review/source-only-ready.json), [setup](SETUP.md).

## Retained focused evidence

The [attempt inventory](worker-feedback/attempts.json) retains six records:
three no-compiler preparations, the old pilot's version-banner setup failure,
the old-header pilot pass, and the final-header pass. Every completed tool
result has a separate retrieval receipt. The [feedback manifest](worker-feedback/manifest.json)
verifies 79 artifacts and contains no compiled or seed objects.

The old pilot's first attempt stopped before launching the driver/compiler:
Rocq prints version `9.2`, whereas the helper initially expected `9.2.0`.
The corrected helper matches the normalized banner exactly and checks exact
installed package versions: coq-core/rocq-core/rocq-runtime 9.2.0,
rocq-prover meta.1, Equations 1.3.2+9.2 and Stdlib 9.1.0. OCaml 4.14.2 and
Dune 3.23.1 are checked exactly. The failed record remains failed.

The exact final-header command was:

```sh
python3 _build/resource-conditional-observation-20261107/feedback/check.py 01 --compile --seconds 60
```

It passes in 0.556649 seconds with eight closed explicit reports. Actual session
2237 was retrieved before its [receipt](worker-feedback/final-header/checks/01/tool-retrieval.json).
The 143 seeded pairs had exact accepted source/object provenance; they were a
warm pool, not the candidate's asserted closure. The two parent/child logical
loadpath warnings remain recorded. Fresh acceptance above supersedes this
warm check for source/kernel/assumption evidence.

The result establishes the low-payload `Good(P,b)` interfaces and their exact
ranks. It does not establish raw source-rule closure, operational output or
stream evidence, a uniform native worker, iteration, termination or internal
soundness. [Mathematical scope](SOURCE-REVIEW.md).
