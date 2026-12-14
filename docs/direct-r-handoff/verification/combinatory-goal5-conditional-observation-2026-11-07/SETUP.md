# Conditional-observation gate

The one-module gate is [accepted](acceptance/final.json), including complete
recursive VM checking, fresh pristine comparison and a separate
[all-prior-proof release](acceptance/release-final.json). [Commands and retained
results](COMMANDS.md) report the exact stages and retrievals. The
[source review](SOURCE-REVIEW.md) states the limited mathematical scope.

The frozen source is `ResourceConditionalObservations.v`, SHA256
`c5be631a16f520e4b7b8d77a67be0f9795c861c7c4d9b96aea6c36319f8f2ec7`.
It adds 27 public declarations: 19 definitions and eight theorems. Actual
registered-source discovery finds 29 sources, comprising the candidate and
28 unchanged dependencies in three original logical libraries.

The baseline captures all 2,329 prior proof sources, 103 core/ZFC files,
14 existing configuration files, toolchain versions and HEAD/index/staged
state. Baseline self-consistency Dune SHA256 is
`c79397136a011c787a312e42b17ab183707f8b5451d414d1b423dd626dd44204`.
Promotion waited until the main three-module gate was accepted and archived.
The exact [reviewed insertion](review/dune-proposed.diff) adds one module and
a dedicated alias reached from the cumulative audit. Final Dune SHA256 is
`7d509a16ff20d80fc619ca0fb5a7a66af7a35fdff4b35755e8ca56aa67155a20`.
No earlier declaration, alias or rule was removed.

The [runner diff](review/runner-template.diff) changes only task/audit paths
and names in 14 reviewed scripts. Full source-only, exhaustive coverage,
recursive kernel, pristine inventory and exact source/object/registration
checks remain intact. Fresh/kernel budgets were 1,200 seconds each; pristine
budgets were 600 seconds. No warm object entered fresh acceptance. The sealed
source-only snapshot contained 35 files and the pristine snapshot 14; root
verified every hash and zero compiled objects before authorizing the builds.
[Prelaunch evidence](review/source-only-ready.json).

A separately pinned [release guard](review/release.py.snapshot) enforces every
prior proof hash, no unexpected new proof, the exact promoted candidate,
current configuration and Git state before and after the generic final
verifier and before archive. All checks pass. The earlier accepted archive's
230 files, including its manifest, and 133 canonical references remain
byte-identical. All 2,329 previous proofs are preserved.

The new acceptance archive verifies 118 artifacts and 49 canonical references.
Every actual checker completion and the archive completion were retrieved;
no checker remains active. Earlier draft preparation and all six focused/
preparation attempts remain separate historical evidence. This is a scoped
dependency-closure audit, not full repository CI. No PDF was rebuilt for this
additive proof module.
