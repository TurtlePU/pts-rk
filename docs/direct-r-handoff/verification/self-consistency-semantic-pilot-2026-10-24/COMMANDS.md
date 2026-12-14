# Semantic feasibility pilot — 24 October 2026

Outcome: a checked obstruction to the direct function-space M1 candidate,
native source-conversion transport, and actual internal algebra laws for
abstract normal-reduct predicates. **M1/M2 remain incomplete; uniform BS is
not ruled out.** See the exact application/strip obligations in
[SEMANTIC_PILOT.md](../../../../theories/self_consistency/SEMANTIC_PILOT.md).

No commit, push, cleanup, new Agda check or full repository CI was requested
or performed. HEAD remains `0b1bba84aad6d1bb63383223a3fd94121342c626`.
Repeated user continuations resumed the same pilot; no interrupted proof run
is counted as successful. No Rocq/Dune process from a previous turn remained.

## Frozen sources and scope

| Module | Public endpoints | SHA256 |
| --- | ---: | --- |
| ApplicationInvariantPilot | 26 | `87b4fbf2e04a22861e8b0a47a377861e6f67bdb19d930d9baba2afe06aada592` |
| ConversionInvariantPilot | 18 | `dafc5de2e1bfd360e12a4e833617a8cec840db9c5dac8b6a9377dc569a09fcd0` |
| InternalNormalTransport | 12 | `74e24435cdb194c59771e92d96b9dcf4af9b839571db13918fa383b8431ebffd` |
| SemanticInvariantPilotAudit | all 56 | `2c2b496ff201868d960248d8fcac12cecb30055655f8e13d34ac06ca66d1ed0d` |

The application module uses ORIGINAL annotated syntax and Typing.typ to
exhibit head-observation counterexamples and the exact product-rank growth.
Its normal-but-divergent application counterexample is NOT claimed typable.
The literal double-negation rank calculation is not a CPS formalization or
an impossibility result for all continuation representations.

The conversion module is native Rocq mathematics: untyped confluence gives
transport of an existing normal reduct, also along accepted independent
EqualityCode certificates. Normal output agreement alone is not transitive.
The internal module constructs closed ORIGINAL PTS terms for bidirectional
transport's reflexivity, symmetry, transitivity and forward projection,
binding abstract C/NF/Down parameters. It does not implement concrete NF,
Down, source strip, normalization or soundness.

## Exact fresh audit

Pinned environment: PATH prefix `/Users/akuklev/.local/share/pts-rk-ci/bin`,
OPAMROOT `/Users/akuklev/.local/share/pts-rk-ci/opam`, OPAMSWITCH `pts-rk-ci`.
Actual probes report Rocq 9.2, OCaml 4.14.2 and Dune 3.23.1.

```sh
bash -n docs/direct-r-handoff/verification/self-consistency-semantic-pilot-2026-10-24/AUDIT.sh
bash docs/direct-r-handoff/verification/self-consistency-semantic-pilot-2026-10-24/AUDIT.sh
```

Both exit 0. The immutable script records every subcommand, UTC interval
and exit status in `evidence/audit/commands.txt` and `status.tsv`.
The run starts 15:22:07 and finishes 15:22:52 UTC (45 seconds):

- Baseline: `/tmp/pts-rk-semantic-pilot.dD0ahC`, captured 15:05:32 UTC.
  It records 682 existing proof/source inputs, including all frozen-ZFC files.
- Fresh build directory: `/tmp/pts-rk-semantic-pilot-fresh.ekQrur`.
  Actual focused alias build 15:22:25–32, exit 0; 28 source modules compile.
- Reports: 56 new endpoints and one inherited report, all 57 closed.
- Full recursive VM-enabled `rocq check`: 15:22:32–43, exit 0.
- Pristine tree: `/tmp/pts-rk-semantic-pilot-pristine.P8z6n6`, revision
  `723cf2ec61c737ae82ba33d2e7db44f650122b0e`. Its build and kernel replay
  finish 15:22:18 and 15:22:25, both exit 0.
- Complete kernel inventories match: only upstream
  `Stdlib.Logic.FunctionalExtensionality.functional_extensionality_dep`;
  no type-in-type, unsafe (co)fixpoints or assumed positivity. The individual
  new theorem reports have no assumptions.
- Original 12 kernel files equal pristine; frozen ZFC equals `ffa7131`.
  Before/after source manifests match. All prior inputs except the explicitly
  additive Dune/Audit registration remain byte-identical. HEAD, full index
  entries/flags and cached diff match the before snapshot.

Actual closure: original kernel (12), NormalizationComplexity Rank/Greedy/
RedexRanks (3), shared DirectRCommonCodes/Eval/Kernel/Check/Structural (5),
NativeProofCodes/InvariantObstructions/CertificateAdequacy/NormalFormCoherence
(4), and the four new modules. It does not import NativeCanonicity, the set
models or either arithmetic interpretation. Existing loadpath/notation
warnings are retained in the log; no check was disabled or weakened.

This focused build does not rebuild the full self-consistency Audit or
claim full repository CI. Its full recursive kernel replay certifies this
actual dependency closure. The successful audit script is tied to its
recorded before snapshot; a future continuation must take a new baseline
and use a new evidence destination, not edit this successful run.

## Worker attempts, including failures

`evidence/application/RESULT.md` and `evidence/conversion/RESULT.md` retain
the exact per-attempt commands, immutable source/runner snapshots, hashes,
start/end times, logs and exit codes. No failed attempt is omitted.

- Application worker `/tmp/pts-rk-application-invariant.azxZIR`: dependency01
  passes; attempt01 fails exposing the Normal alias, attempt02 fails on an
  equality orientation, attempt03 passes the initial version, and attempt04
  passes the final 26-endpoint version at 15:15:11. Its 26 standalone reports
  close 15:15:20–21. No timeout.
- Conversion worker `/tmp/pts-rk-conversion-pilot.7CrlTF`: attempt01 fails
  because `Transitive` is not in scope; explicit quantifiers fix the statement.
  Attempt02 passes 15:12:09, and all 18 reports close 15:12:25–26. No timeout.
  That worker used the coherent earlier application object; the authoritative
  fresh audit above recompiles the FINAL sources together. Do not mix worker
  objects from different attempts.
- Internal algebra worker `/tmp/pts-rk-normal-transport.2EaxE6`: attempt01
  passes (exit 0), with source/log/times retained. Its exact invocation was:

```sh
opam exec -- rocq compile \
  -Q /tmp/pts-rk-combinatory-bridge-fresh.jCfLmt/default/theories PTSrk \
  -Q /tmp/pts-rk-combinatory-bridge-fresh.jCfLmt/default/theories/Interpretation_of_R Interpretation_of_R \
  -Q /tmp/pts-rk-normal-transport.2EaxE6 PTSrk.SelfConsistency \
  /tmp/pts-rk-normal-transport.2EaxE6/attempt01.v
```

The audit's original-typing certification, not an alternative typing
relation, is the result of the shared named-term assembler/checker.
Independent read-only review found no rank or scope error in the internal
algebra or final pilot exposition.

Diagnostic limitations: an initial unscoped Git-status listing was too large;
subsequent inspections were scoped. Historical handoff's self_consistency/
NativeCanonicity path does not exist: the current file is
`theories/CombinatoryLogic-rk/NativeCanonicity.v`. RankObstruction is in
self_interpreter, not CombinatoryLogic-rk. These failed file reads were not
proof/build failures. An unpinned worker tool probe failed before the pinned
environment was selected. No theorem relies on those failed probes.

## Roadmap PDF and evidence archive

```sh
bash theories/self_consistency/build-note.sh DIRECT_ROADMAP
swift docs/direct-r-handoff/verification/self-consistency-direct-roadmap-2026-10-22/inspect.swift theories/self_consistency/DIRECT_ROADMAP.pdf /tmp/pts-rk-semantic-pilot-note.ldcvaD/rendered
bash -n docs/direct-r-handoff/verification/self-consistency-semantic-pilot-2026-10-24/ARCHIVE.sh
bash docs/direct-r-handoff/verification/self-consistency-semantic-pilot-2026-10-24/ARCHIVE.sh
```

Document build 15:34:26–31 UTC, exit 0; build directory
`/tmp/pts-rk-consistency-note.cxWCNx`. PDF inspection exits 0: seven nonempty
pages, eight links, required text/mathematics checks and all-page rendering.
All seven pages visually reviewed, including the new pilot on pages 4–5.
The application witness and target-sorting requirement also received an
independent mathematical review against the original rules.

ARCHIVE copies this run's exact sources, worker attempts, logs and document
source/PDF; `evidence.sha256` and `archive-check.log` verify the copies.
Compiled objects, render caches, pristine tar and unrelated raw Git index/
cached-diff contents are deliberately excluded. Index equality digests are
retained. Existing logs and evidence packages are not changed.

Archive exit 0: 133 files, 1.4 MiB for the complete evidence package.
Final check (`bash -n .../FINAL.sh`, then `bash .../FINAL.sh`) passes with
exit 0 at 15:42:05 UTC. It verifies all archived hashes, exact frozen
source/document copies, all preserved old inputs, one-to-one coverage of
the 56 public declarations by assumption reports, unchanged HEAD/index/
cached diff, and scoped whitespace checks. Temporary final-check records:
`/tmp/pts-rk-semantic-pilot-final.ByCppW`.

Final roadmap SHA256: TeX
`7d6684b2f444b1738fed99fbe26870731a5953e125df1caaa06cc36685dde9ab`, PDF
`418f14d518c7b3d03f1b493f9d58aa847314210548b24bc79bc24a6af64420ba`.

First remaining mathematical goal: choose a coded/stratified invariant and
construct annotated substitution composition with target formation at its
exact source/output levels. For conversion, construct internal strip with
independent step provenance and sufficient output resources. M1/M2 are not
completed by the checked abstract algebra.
