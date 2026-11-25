# Negative source bridge — 24 October 2026

This is a fresh, independent continuation record. Earlier evidence and proof
bodies are preserved. No staging, publication, or cleanup is performed.

## Baseline and preparation

`bash CAPTURE.sh` captures 558 existing Rocq/Dune source hashes, exact old
registration/aggregate files, HEAD, worktree status and the complete Git index
entry inventory/cached diff before continuation edits. It refuses overwrite.
The pinned toolchain is Rocq 9.2.0, Dune 3.23.1, OCaml 4.14.2,
Stdlib 9.1.0 and Equations 1.3.2+9.2; exact output is in `baseline`.

`bash PREPARE.sh` passed all seven scaffold stages at 04:19:20 UTC: shell
syntax, 27 positive/negative gate tests, refused unfrozen audit and worker
archive (expected exit 2), protected baseline (2), rejected malformed kernel
inventory (1), and unchanged baseline source hashes (0). Exact commands,
start/end times, expected/actual exits and driver hashes are in `preparation`.
These are audit-driver checks, not proof verification.

## Frozen proof audit — PASS

Root authorized three frozen modules and additive registration only:
CheckerNegativeBridge (54 public endpoints), CheckerTruthCoherence (23), and
CheckerGuardAgreement (19). NegativeBridgeAudit checks and prints all 96;
exact final hashes are in `frozen-sources.sha256`. No earlier proof body changed.
`AUDIT.sh` snapshots a read-only driver
and baseline before launching `RUN-AUDIT.sh`; a later live edit cannot change
the executing driver. It checks additive registration, all older proof bodies,
new source safety, full Check/Print coverage including proof-mode Definitions,
fresh absolute Dune output, every compiled dependency, and complete recursive
VM-enabled kernel checking. The complete kernel inventory must equal a fresh
pristine upstream build, with all unsafe categories absent. Source and driver
hashes are checked again afterward. No full-repository CI claim is intended.

Audit and worker archives retain one byte-exact readable copy per file,
verified with `cmp`; there are no redundant normalized/raw source copies.
Compiled objects and caches are excluded. Failed worker attempts remain in
their original order with their exact command, source snapshot, times and exit.

Actual command, from the repository root:

```sh
bash docs/direct-r-handoff/verification/self-consistency-negative-bridge-2026-10-24/AUDIT.sh
```

The run passed, execution exit 0 and archive exit 0:

- Launch: 04:33:07 UTC; all final gates passed by 04:38:11 UTC.
- Fresh compilation: 04:33:24–04:35:12 UTC, 108 seconds; all 92 dependency
  modules and exactly 763 closed reports, including all 96 new endpoints.
- Full recursive VM-enabled kernel check: 04:35:12–04:38:04 UTC, 172 seconds.
- Full raw context inventory equals freshly rebuilt pristine upstream:
  inherited `functional_extensionality_dep` only; no unsafe entries.
- All 27 gate regressions, exact public coverage, original-kernel/frozen-ZFC,
  old-body/additive-registration, source safety/whitespace, and before/after
  source and immutable-driver checks pass. No gate was weakened or skipped.

Fresh absolute build: `/tmp/pts-rk-negative-bridge-fresh.pD9otY`.
Live logs: `_build/self-consistency-negative-bridge-audit.cExZut`.
Durable exact archive: `audit.SHUTfG`, including commands, versions,
start/end/exit ledger, full output, frozen baseline/source/driver snapshots.
This is a focused complete dependency audit, not full repository CI or a
fresh run of the older full aggregate.

## Worker histories and limitations

```sh
bash docs/direct-r-handoff/verification/self-consistency-negative-bridge-2026-10-24/ARCHIVE-WORKERS.sh
```

Archive `workers.LaGKWK` preserves all 36 main compilation attempts and
separate dependency/assumption checks, with exact per-attempt source,
commands, timestamps, exit codes and logs; every archive copy was byte-checked
and worker hashes remained stable. No compiled objects or caches were copied.
Final worker checks: bridge attempt 17 (04:25:08–04:25:12 UTC), coherence
attempt 08 (04:28:41–04:28:48 UTC), guard agreement attempt 11
(04:31:22–04:31:37 UTC), all exit 0. Separate bridge/guard assumption checks
pass with 54/19 closed reports; the integrated fresh audit supplies all 96.

Earlier failures are retained, not relabelled successes: bridge attempt 01
has missing executable/PATH exit 127, attempt 02 a missing DirectRLogic
dependency; later attempts fix ordinary elaboration errors. The guard worker
freshly builds four missing older dependencies, retaining the first failed
FiniteFragmentTables load-path attempt and its successful retry. Full details
are in the worker status table and raw logs. No timeout or disabled guard,
universe, positivity or kernel checking was used.

Git index entries and the cached diff were also compared with the captured
baseline after compilation; both following commands exited 0:

```sh
git ls-files --stage | cmp docs/direct-r-handoff/verification/self-consistency-negative-bridge-2026-10-24/baseline/index-entries.txt -
git diff --cached --binary | cmp docs/direct-r-handoff/verification/self-consistency-negative-bridge-2026-10-24/baseline/index.diff -
```

## Mathematical boundary

The negative adapter has exact full-type rank 5. Truth coherence transfers
arbitrary generated Horn proofs to literal checker acceptance. The old guard
and Enum_2 are literally equal; composing their actual rejection term gives
a closed fixed-fragment Horn refuter of full-type rank 4, with no refuter
supplied as an input. That last assembly intentionally imports the previous
externally certified rejection schema, whose certification uses native
normalization/canonicity. It is not a canonicity-free internal construction,
an internal negative-branch generator, or one all-budget consistency proof.

Captured raw logs retain exact whitespace. The source/script whitespace gate
does not assert that external diagnostic output is whitespace-normalized.

## Roadmap build and inspection — PASS

```sh
bash docs/direct-r-handoff/verification/self-consistency-negative-bridge-2026-10-24/NOTE.sh
```

Build exit0, 04:39:24–04:39:29 UTC; inspection exit0, 04:39:29 UTC.
Eleven nonempty pages, six links, required text/mathematics and all-page
rendering pass. Pages1 and7–11 visually reviewed; no clipping or missing
formula glyphs observed. Temporary evidence:
`/tmp/pts-rk-negative-bridge-note.MCoFJb`; TeX build:
`/tmp/pts-rk-consistency-note.j2J7F0`.

Exact copy/archive command (exit0):

```sh
note_archive=$(mktemp -d docs/direct-r-handoff/verification/self-consistency-negative-bridge-2026-10-24/note.XXXXXX)
while IFS= read -r note_file; do
  cp "$note_file" "$note_archive/$(basename "$note_file")"
  cmp "$note_file" "$note_archive/$(basename "$note_file")"
done < <(rg --files /tmp/pts-rk-negative-bridge-note.MCoFJb -g '!*.png' -g '!text.txt')
cp /tmp/pts-rk-negative-bridge-note.MCoFJb/rendered/text.txt "$note_archive/text.txt"
cmp /tmp/pts-rk-negative-bridge-note.MCoFJb/rendered/text.txt "$note_archive/text.txt"
cp docs/direct-r-handoff/verification/self-consistency-negative-bridge-2026-10-24/NOTE.sh "$note_archive/NOTE.sh"
printf 'Archive: %s\n' "$note_archive"
shasum -a 256 -c "$note_archive/inputs.sha256"
shasum -a 256 -c "$note_archive/outputs.sha256"
```

Resolved durable archive: `note.PuajL7`. Source snapshot, driver, exact
commands/start/end/exits, TeX/version/inspection logs, extracted text and
source/PDF hashes retained; generated image caches excluded. The source
and PDF hashes recheck successfully after archival. No proof or frozen
audit-driver change was made while preparing documentation.

Final fail-fast checks also pass (exit0; exact output in final-check.log):

```sh
set -euo pipefail
git diff --check -- theories/self_consistency/README.md theories/self_consistency/EVIDENCE.md theories/self_consistency/DIRECT_ROADMAP.tex docs/direct-r-handoff/STATE.md docs/direct-r-handoff/DECISIONS.md docs/direct-r-handoff/BUILD.md
shasum -a 256 -c docs/direct-r-handoff/verification/self-consistency-negative-bridge-2026-10-24/frozen-sources.sha256
shasum -a 256 -c docs/direct-r-handoff/verification/self-consistency-negative-bridge-2026-10-24/note.PuajL7/outputs.sha256
bash -n docs/direct-r-handoff/verification/self-consistency-negative-bridge-2026-10-24/NOTE.sh
git ls-files --stage | cmp docs/direct-r-handoff/verification/self-consistency-negative-bridge-2026-10-24/baseline/index-entries.txt -
git diff --cached --binary | cmp docs/direct-r-handoff/verification/self-consistency-negative-bridge-2026-10-24/baseline/index.diff -
```
