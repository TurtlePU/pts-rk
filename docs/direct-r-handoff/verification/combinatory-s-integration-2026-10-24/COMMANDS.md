# Saturated S and logical naturality — 24 October 2026

HEAD remains 0b1bba84aad6d1bb63383223a3fd94121342c626. All preceding
uncommitted combinatory work, concurrent developments and the index are
preserved. No commit/push, reset or unrelated cleanup was performed.

## Results and diagnostics

Three new safe modules, 615 lines: CombinatoryTransport (143),
CombinatorySLogical (345), NormalizedModelLogical (127). The literal S
result-type square, six-application spine and full typed-fibre beta equation
are derived for arbitrary ranks, contexts and typed telescope substitutions.
The normal-model substitution laws allow arbitrary valid target guards and
application certificates. No original rule, annotation, eta or cumulativity
change, new axiom or unchecked proof escape is introduced.

All attempts and their immutable snapshots/commands/exits are retained in
the worker ledgers: [transport](transport/COMMANDS.md),
[semantic laws](model-logical/COMMANDS.md), [dependent S](s-logical/COMMANDS.md),
and [safe recursor probes](recursor/COMMANDS.md). Prefix/breakpoint tests
are diagnostics, not full-module checks. Interrupted elaboration is not a
proof rejection. The ten auxiliary canonical-unfold probes are also retained.

Final isolated fresh checks, all exit 0/zero warnings:

- Transport07: 07:02:36–07:02:58 UTC.
- Semantic16: 07:08:46–07:12:44 UTC.
- S23: 07:38:25–07:38:49 UTC.
- Recursor positive controls16: 07:09:22–07:13:26 UTC. These interpret only
  the stated minimal signature, not the complete literal QIIRT.

Final S read-only review verifies that no output-type hypothesis or arbitrary
source-certificate uniqueness is hidden. Its abstract-context generic proof
is specialized canonically only after all guards and beta have been derived.
The paper's excerpt and claims match that public interface. The semantic
law prose was separately reviewed against all eight actual signatures.

## Fresh aggregate and integrity

PASS 07:38:33–07:42:30 UTC (237s), exit 0, zero warnings. All 90 live modules
occur in the fresh closure and match their checked copies. CHECK-SOURCES
passes in full: all 86 preceding Agda bodies and 153 original proof/configuration
bodies are byte-for-byte preserved; no unsafe escapes in the three additions.

```sh
AGDA_BIN=/tmp/pts-rk-agda-2.8.0.MvVO53/agda CUBICAL_DIR=/tmp/pts-rk-agda-2.8.0.MvVO53/cubical bash theories/CombinatoryLogic-rk/check-agda.sh
bash docs/direct-r-handoff/verification/combinatory-s-integration-2026-10-24/CHECK-SOURCES.sh /tmp/pts-rk-combinatory-agda.sA2u0j
```

The combined run uses the unchanged fresh-check driver, copied sources,
isolated config/data and --safe --no-default-libraries --ignore-interfaces.
Exact command, times, versions, source manifests and completion status are
archived under aggregate/. Pinned compiler: Agda 2.8.0-3d04bac; Cubical v0.9
b150186d2544e7efeddd31e5d14a8b9ecbb100f7.

CHECK-SOURCES compares all 153 original Agda/Rocq/MM0/Dune source bodies
with HEAD and all 86 preceding Agda bodies with the immediately preceding
checkpoint. Everything adds only three imports. It also scans the additions
for escapes and verifies all 90 live modules against the fresh checked closure.
No Rocq/MM0/full-repository CI rerun is claimed.

## Note and PDF

```sh
bash theories/CombinatoryLogic-rk/build-note.sh
swift docs/direct-r-handoff/verification/combinatory-s-integration-2026-10-24/inspect.swift theories/CombinatoryLogic-rk/CombinatoryPTS-rk.pdf /tmp/pts-rk-combinatory-note.2txsWm/inspection
```

Build/validation PASS 07:38:34–07:38:51 UTC, exit 0. Inspection passes:
45 nonempty rendered pages, complete three-page MM0 appendix, 72 Rocq/67
Agda badges and 184 links. Proof targets exist, required content/section-order
checks pass, and the actual source excerpt is Pygments-highlighted. Pages
10/11/19/20 were visually inspected. Inspection was repeated once to retain
its exact stdout/stderr in inspection.log; both runs pass.

ARCHIVE.sh retains exact evidence and source snapshots without interface,
PDF or raster/TeX caches. Raw logs are not rewritten for whitespace.
Authored source/prose whitespace is checked separately.

## Remaining boundary

The literal QIIRT mutual interpretation, dependent completeness/equality
reflection, direct dependent binder-free evaluation, full definitional
canonicality contract, Church realization and uniform internal soundness/
consistency remain open. Semantic Pi-sub still uses native lift; the exact
derived-pairing adapter is not supplied by this checkpoint.

Next: a termination-checked computed-type interpretation, first on the
identity-substitution minimal signature. A displayed graph avoiding recursive
evaluation at synthesized source types is a possible design, not a theorem.
Prove its totality/functionality and literal path laws rather than importing
the cited paper's termination override or assuming interpretation coherence.
