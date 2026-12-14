# Recovery of the interrupted triple acceptance

The old fresh build finished with exit0, and its surviving log contains424
distinct public-declaration reports, each closed under the global context.
This is **not complete acceptance**: recursive kernel checking was never
launched, and the source snapshot, compiled dependency closure and audit
metadata no longer survive. A new complete fresh acceptance is required.

This recovery began November4 UTC and continued after local midnight
November5 in Europe/Berlin. It performs read-only source/evidence checks;
it does not rerun a proof build or kernel checker. Only this new recovery
directory was written.

## Preserved facts

- All1752 prior proof-source hashes match the durable turn baseline.
- All21 final proof-source hashes match the October30 final-freeze addendum.
  Each also has an exact source version in the durable worker archives.
- All246 artifacts covered by the four worker manifests verify:56 validity,
  62 assembly,82 context/standard realization and46 root artifacts.
- Current HEAD, Git index and staged-diff hashes match the retained worker-root
  baselines. No new conclusion about the missing whole-snapshot or compiled
  dependency manifest follows from these checks.
- The retained fresh log has5123 lines and424 matching, unique
  `AUDIT-BEGIN`/`AUDIT-END` pairs. Every marked block has exactly one
  `Closed under the global context` report. The log includes inherited
  load-path warnings; this report does not assert a warning-free build.

[result.json](result.json) records the hashes, exact durable source-version
paths, module counts and validation result.
[declaration-reports.json](declaration-reports.json) records all424 names.
The [verification script](verify-recovery.py) checks sources and evidence only.

## Old build and retrieval chronology

The start file was read during recovery as `2026-10-30T19:03:06Z`, before that
file subsequently disappeared. The preserved completion timestamp is
`2026-10-30T23:19:09Z`, and the preserved exit code is0. The timestamp interval
is15,363 seconds (4h16m03s). It is an elapsed interval, **not compiler CPU time**;
CPU, scheduling and possible suspension are not separable from the retained
evidence.

Root reports retrieving attached session49741 with `write_stdin`, obtaining
exit0 and `fresh: exit 0`, then recording a post-retrieval observation at
`2026-11-04T22:56:19.456692+00:00`. This is the timestamp of that subsequent
observation, not an invented exact retrieval instant. Completion preceded the
observation by430,630.456692 seconds. The gap is not attributed to the compiler.

The original fresh log, exit code and end timestamp were copied once into
[old-survivors/](old-survivors/), with their exact hashes and capture time in
[survivors.json](survivors.json). No historical log was reconstructed.

## Two observed states of temporary evidence

The first recovery inventory found empty `snapshot/` and `pristine/`
directories. `fresh-build/` retained only14 files: three `.vo/.glob/.aux`
triples for `ResourceTripleAudit`, `ResourceAnalysisTripleGuards` and
`ResourceAnalysisTripleValidityRealization`, plus Dune `.db`, `.digest-db`,
`.filesystem-clock`, `.lock` and `trace.csexp`. Thus even that state lacked the
dependency closure needed for recursive kernel checking. No source `.v` files
remained in the old snapshot or build directory.

At that time the start/end/exit files, Git hash baselines and pristine end/exit
files were also readable. Pristine build and kernel exit files both said0,
with end times19:03:09Z and19:03:15Z on October30. Their logs, checked objects
and complete assumption inventories were already missing, so those status
files alone could not re-establish the pristine comparison.

During the investigation further temporary files disappeared. At capture time
`2026-11-04T23:00:19.724370+00:00`, only `fresh.log`, `fresh.end` and `fresh.exit`
remained. Those three files are the actual copied survivors. Earlier directory
contents and timestamp values above are observations from the recovery tool
results, not recreated original files. The cause of disappearance is unknown.

Missing artifacts include the original runner and preparation/finalization
scripts, `modules.json`, `freeze-confirmation.json`, `snapshot-hashes.json`,
toolchain-version log, retrieval records, generated audit source, coverage
metadata, source snapshot, recursive kernel result, pristine logs/inventories
and final acceptance result. The prior independent script review retains
script hashes and review findings, not the missing scripts themselves.

## Reuse and required acceptance

Reuse the exact final21 sources and their focused evidence, the unchanged1752
baseline, the frozen public-declaration inventory and the preserved successful
aggregate log. The [final-freeze addendum](../worker-validity/review/CURRENT-FREEZE-ADDENDUM.json)
retains all21 final hashes and the hash of the now-missing freeze file.
The [script review](../worker-validity/review/script-review/review-validation.json)
retains the old script hashes and declaration-coverage review.

Do not treat surviving or recovered worker cache objects as the missing fresh
dependency closure. Do not backfill historical commands, timestamps, versions
or assumption inventories. A new explicitly dated runner may use the durable
accepted lifting audit as a template; it is a new run, not recovery of the
missing old script bytes.

The necessary acceptance remains: a new source-only snapshot and source/Git
freeze; fresh full build with all424 reports; complete recursive VM kernel
checking; fresh pristine build/kernel and complete assumption-inventory
comparison; compiled/frozen/live source agreement; coverage and prior-source,
HEAD/index/staged-diff preservation; retrieved results and durable archive.
Root owns that new acceptance. This report makes no full acceptance,
general-substitution, original-PTS adequacy or internal-consistency claim.
