# Concrete Horn continuation — independent verification

## Roadmap build and inspection

Exact command: `bash docs/direct-r-handoff/verification/self-consistency-concrete-horn-2026-10-24/NOTE.sh`.
Both recorded note builds/inspections pass. Final build 04:01:56–04:02:00 UTC,
inspection 04:02:00–04:02:01, exit0: ten nonempty pages, six links, required
text/mathematics and every page rendered. Pages1/7/8/9/10 were visually
reviewed in the first build; changed pages7/8/9 reviewed again after explicitly
distinguishing the source and query carriers. No clipping/overflow was found.
Final source SHA256 c1f48d5339ba9549c5eb351c97fe4c22e71a36d2e349615881d8b59bf90f733b;
PDF SHA256 1ad23c13f8268663d67626233012220d3bc62e50023a7cb36e2d4d1ceaa2fb94.
Evidence retains exact source snapshots, commands, versions, logs, start/end,
exits and hashes in note.Ft7Mrq and note.KkyJ0I; final build directory
/tmp/pts-rk-consistency-note.VbWjdG. The first archive glob accidentally copied
rendered PNG caches too; all twenty copies were byte-compared and moved out
to /tmp/pts-rk-concrete-note-render-copies.l6TAvD (originals also remain in
the temporary note workers). The corrected archive script excludes PNGs.
No generated image caches are retained in repository evidence.

The roadmap records the genuine finite graph interpretation and source-proof
producer separately from the still-open negative interpretation. Its proposed
Enum_2 continuation bridge is expressly unformalized. No completion of
milestone4, all-budget soundness or consistency is claimed.

The final scope is CheckerHornGraph (44 public proof endpoints),
FiniteCheckerInterpretation (31) and CheckerHornGeneration (28), with the
103-endpoint ConcreteHornAudit and alias concrete-horn-audit. Root froze all
three proof bodies; their hashes were independently checked. The integrated
fresh audit passed, exit 0, with archival exit 0. It freshly compiled 84
native modules, checked exactly 756 closed assumption reports and all 103
public Check/Print pairs, and recursively checked the entire dependency
closure with the VM backend. Full raw inventory equals fresh pristine.

The one-shot CAPTURE.sh records all existing Rocq proof and Dune hashes,
exact registration/aggregate snapshots, worktree/index state, toolchain and
disk observations. All existing proof bodies must remain unchanged. The
prior uniform-Horn evidence is reused as a driver design, never modified.

The intended independent audit uses a new absolute Dune dependency closure,
fresh pristine upstream, all public Check/Print declaration coverage, every
closure assumption report, and complete recursive VM-enabled kernel checking.
Full raw inventories must agree with pristine and contain no unsafe entry.
Only explicitly reviewed additive module/alias/import registrations are
permitted. Each run executes an immutable driver snapshot and retains exact
commands, times, exits, failures, source hashes and byte-exact raw logs.

This is a focused proof continuation, not full repository CI or a claim that
internal finite-fragment soundness has been completed.

## Baseline and scaffold checks

CAPTURE.sh succeeded at 2026-10-24T03:38:16Z, preserving 554 proof/Dune
hashes at HEAD 0b1bba84aad6d1bb63383223a3fd94121342c626. The self-consistency
and combinatory registration diffs were empty. The existing unrelated dirty
documentation/tooling and untracked BZC/evidence files were left untouched.
Disk had approximately 144 GiB free; no cleanup was performed.

Exact command: `bash docs/direct-r-handoff/verification/self-consistency-concrete-horn-2026-10-24/CAPTURE.sh`.
The pinned versions were recorded (Rocq 9.2.0, Dune 3.23.1, OCaml 4.14.2,
Stdlib 9.1.0, Equations 1.3.2+9.2).

`bash docs/direct-r-handoff/verification/self-consistency-concrete-horn-2026-10-24/PREPARE.sh`
passed all seven expected-result stages at 03:39:55Z, exit 0. Shell syntax
and all 22 positive/negative structural regression tests passed. Unfrozen
audit/archive launchers and a repeated baseline capture correctly returned
2. Equality of malformed kernel reports correctly returned 1. All 554
baseline sources still matched their hashes. Exact commands, raw output,
expected/actual exits, UTC start/end and driver hashes are in preparation/.

The launcher now also snapshots the baseline registration/hash evidence and
the final frozen-source manifest, not just executable drivers. A new gate
requires that manifest to cover precisely the approved new modules and
aggregate. Those frozen hashes are checked before and after proof checking.
These additions prevent unnoticed changes to the audit's comparison inputs.
No theorem compilation or kernel verification is claimed by these tests.

## Final scope, registration and worker evidence

Root authorized the exact three-module scope and additive registrations.
Only the three modules and ConcreteHornAudit were added to Dune; the new
concrete-horn-audit alias depends on ConcreteHornAudit.vo. The full Audit.v
received exactly one import line. Existing proof bodies remain unchanged.

Coverage includes all 103 theorem-like and proof-mode Definition/Fixpoint
declarations, including native_proof, expression_proof, decision procedures
and all Example regressions. Five additional gate tests protect this
Type-valued Defined coverage and comment handling, for 27 tests total.
The aggregate SHA256 is
b740679fc490a5643fb0b7449d117f8f20b37d9ac97e09665d96cec00f74754b;
all four hashes are in frozen-sources.sha256. The deferred binary helper is
not in the scope or library.

The first aggregate-generation orchestration command failed before writing
the aggregate because a local JavaScript variable shadowed the output helper
(`TypeError: text is not a function`). The corrected command generated the
aggregate; independent declaration coverage then passed. No proof source was
changed by that orchestration failure.

Exact worker archival command:
`bash docs/direct-r-handoff/verification/self-consistency-concrete-horn-2026-10-24/ARCHIVE-WORKERS.sh`.
It passed, exit 0, retaining workers.oF9AAD. Every included raw file has a
checked byte-exact compressed copy; readable companions are normalized.
Commands, failed attempts, source snapshots, timestamps and captured exits
are retained; no compiled object/cache was copied. Root reported an outer
tool-status anomaly for Generation attempt06; its captured command exit file
is 0. That historical worker stage is not substituted for the fresh audit.

## Integrated fresh run

Exact launch:
`bash docs/direct-r-handoff/verification/self-consistency-concrete-horn-2026-10-24/AUDIT.sh`.
Started 2026-10-24T03:58:54Z. Live immutable run:
_build/self-consistency-concrete-horn-audit.niGyoV; fresh absolute build:
/tmp/pts-rk-concrete-horn-fresh.z9n56W; pristine:
/tmp/pts-rk-concrete-horn-pristine.AajAhj; durable archive: audit.cqtfPa.

The run completed 2026-10-24T04:01:13Z, exit 0; evidence archival also exited 0.

- Fresh pristine build: 03:59:02–03:59:05Z, exit 0; its full kernel check:
  03:59:05–03:59:11Z, exit 0.
- Fresh continuation compilation: 03:59:11–04:00:24Z, exit 0 (73 seconds).
  Exactly 84 compiled native modules map to unchanged live/built sources;
  every one of their 756 Print Assumptions commands produced a closed report.
- Complete recursive kernel check: 04:00:24–04:01:07Z, exit 0 (43 seconds),
  with `-bytecode-compiler yes`, no admitted/skipped modules.
- The complete raw CONTEXT SUMMARY is identical to pristine: only inherited
  functional_extensionality_dep; type-in-type, unsafe fixpoints and assumed
  positivity categories are all explicitly empty.
- All 27 gate regressions and 103 public declaration pairs pass. Exact
  frozen hashes, immutable driver/baseline snapshots, original kernel,
  PR #1 ZFC sources, all preceding proof bodies and precise additive
  registrations remain unchanged. Source safety/whitespace also pass.

Every stage's actual command, UTC start/end and exit is retained in
audit.cqtfPa/commands.txt and status.tsv. Readable logs have independently
checked byte-exact compressed originals. The immutable executed driver and
comparison inputs are retained in audit.cqtfPa/driver/. Worker archive ran
03:58:44–03:58:54Z and retains all available failed/intermediate sources and
statuses; those reused-object worker checks are not the fresh verification.

No proof body was edited during verification; no commit, push, cleanup or
full repository CI was performed. This establishes the concrete finite
checker-Horn interpretation and generated proof construction at each external
budget. It does not establish internal normalization-based Bottom exclusion,
an internal all-budget compiler, or milestone 4 as a whole.
