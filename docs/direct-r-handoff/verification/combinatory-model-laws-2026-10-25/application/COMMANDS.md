# Exact application result type — 25 October 2026

Checks of NormalizedModelApplication.agda use CHECK.sh. Each copies
all current sources into a new mktemp directory, isolates compiler data and
configuration, and records its exact expanded command, source hashes,
snapshot, start/end times, stdout/stderr and exit status.

- `bash .../application/CHECK.sh attempt01`: incremental development check,
  passing exit 0. Existing interfaces come only from the prior fresh90 check.
- `bash .../application/CHECK.sh attempt02 fresh`: independent acceptance
  with `--safe --no-default-libraries --ignore-interfaces`, passing exit 0
  with zero warnings. The source is identical in the first two attempts.
- `bash .../application/CHECK.sh attempt03 fresh`: final acceptance after
  changing only the comment word "postulated" to "assumed", so the broad
  proof-escape scan does not mistake that explanatory comment for a keyword.
  Exact status and timestamps are retained with the attempt; the complete
  aggregate also checks this final source.

The theorem compares actual normalized result types, not assumed result
guards: both normalize the same original singleton substitution. The
primitive application operation accepts the literal identity-substituted
argument guard and proves its exact computed-type equation. No prior proof
body is changed. The complete aggregate is checked separately.
