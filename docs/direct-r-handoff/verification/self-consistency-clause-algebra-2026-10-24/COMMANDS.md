# Guarded-clause algebra continuation — 24 October 2026

Fresh scoped evidence; previous proof bodies and verification records are
preserved. Preparation does not change proof registration, the Git index,
or shared handoff/development documentation. No publication or cleanup.

## Baseline and preparation

From the repository root:

```sh
bash docs/direct-r-handoff/verification/self-consistency-clause-algebra-2026-10-24/CAPTURE.sh
bash docs/direct-r-handoff/verification/self-consistency-clause-algebra-2026-10-24/PREPARE.sh
```

Baseline captured at 06:35:59 UTC, exit 0: 654 existing proof/configuration
paths (556 Rocq, 87 Agda, one MM0, ten configuration files). This includes the
concurrent combinatory natural-model integration, without asserting a new Agda
check. Exact Audit/Dune files, index entries/cached diff, worktree status,
HEAD, disk and pinned toolchain are retained in `baseline`; capture refuses
overwrite. HEAD is `0b1bba84aad6d1bb63383223a3fd94121342c626`.

All seven preparation stages pass at 06:36:51–06:36:52 UTC: shell syntax,
all 27 gate regressions, refused unfrozen audit/worker archive (expected exit
2), protected baseline (2), rejected malformed kernel inventory (1), and
unchanged baseline hashes (0). `preparation` retains exact commands, times,
expected/actual exits and driver hashes. These are scaffold checks only.

The previous uniform-construction audit design is retained: exact public
Check/Print coverage including proof-bearing Definitions, additive registration,
all preceding proof bodies, original kernel and frozen ZFC, fresh absolute
build, complete compiled-source mapping, recursive VM-enabled kernel checking,
full raw inventory equality with freshly built pristine upstream, and stable
before/after frozen sources and immutable driver. No check is weakened.

Run and worker archives retain single byte-exact readable copies, verified
with `cmp`; no duplicate normalized/raw source copies or compiled caches.
Failed attempts remain explicit evidence. Preparation left the source scope
unfrozen; the subsequent frozen attempt is recorded below.

## Working registration

Root subsequently authorized precisely additive working registration of
ClauseDictionaryInterface, GuardedClauseAlgebra, CheckerProofRealization and
ClauseAlgebraAudit, with its focused alias and one full-Audit import. The
additive-registration gate passes. ClauseAlgebraAudit initially imported the
three modules only; the final source freeze below adds its complete public
Check/Print inventory.

ClauseDictionaryInterface is frozen at 28 endpoints and SHA256
`f24eac3eaf5539f4e58456b7db15a8c132b2640dfdeec73667e1fd7331e75784`.
Its worker directory and the two in-progress sibling worker directories are
listed in WORKERS.sh. No previous proof body, index entry, or shared handoff
document was changed by this audit setup.

## Frozen scope and first run — stopped by preservation gate

All three sources were subsequently frozen: ClauseDictionaryInterface (28
endpoints), GuardedClauseAlgebra (44), CheckerProofRealization (32, including
proof-mode Definition `clause_eq_dec`). ClauseAlgebraAudit lists all 104;
exact hashes are in `frozen-sources.sha256`.

```sh
bash docs/direct-r-handoff/verification/self-consistency-clause-algebra-2026-10-24/AUDIT.sh
```

First immutable run: 06:48:51–06:49:00 UTC, execution exit 1, archive exit 0.
The preceding-body gate correctly rejects changes in three independent Agda
files since the 06:35:59 baseline: Everything.agda, NormalizedModelAtoms.agda,
and NormalizedModelComprehension.agda. The audit did not reach proof compilation
or kernel checking. These concurrent files were not edited by this task;
the failure is preserved, not relabelled a successful audit. The original
baseline and checks were retained for the explicit review below.

Live logs: `_build/self-consistency-clause-algebra-audit.SbM1Z5`;
durable archive: `audit.OhXqZe`. Exact driver and full failure log are retained.

Worker archival passed independently:

```sh
bash docs/direct-r-handoff/verification/self-consistency-clause-algebra-2026-10-24/ARCHIVE-WORKERS.sh
```

Archive `workers.8OWOP7` retains exact commands, source/hash snapshots,
times/exits and logs from all three workers, without compiled objects.
Worker files remained stable during copying. These worker checks do not
replace the integrated fresh build and complete kernel audit below.

## Reviewed isolated retry

The root explicitly authorized a stable isolated source copy, not a relaxed
preservation gate. `ISOLATE.sh` retains the original baseline and failed run.
Only its snapshot's successor source manifest changes the three reviewed Agda
hashes listed above. `reviewed-agda-delta.diff` and exact copies of those sources
record the delta; every other preceding proof/configuration hash, including
all Rocq bodies, still matches the original baseline. The two registration
files retain their original baseline and exact additive gate. This is not a
fresh Agda check.

```sh
bash docs/direct-r-handoff/verification/self-consistency-clause-algebra-2026-10-24/ISOLATE.sh
```

Setup began at 07:03:34 UTC; source-copy/hash, original-body, Git worktree
mapping and copied-index checks passed by 07:03:49 UTC. Evidence is retained
in `isolation.7i8CSX`; the stable source root is
`/tmp/pts-rk-clause-algebra-snapshot.d2sg34`. The snapshot uses the original
read-only Git directory, its own copied index and `GIT_OPTIONAL_LOCKS=0`.
The unchanged immutable AUDIT/RUN-AUDIT/gates run against that root; exact
source inputs are retained without compiled objects.

The live index has independent intent-to-add additions since the baseline.
The final checks require all original entries and the cached diff to remain
unchanged, while retaining an explicit additions inventory. They do not
assert total index identity, restore the index, or discard other work.

The retry's live logs are under the snapshot's
`_build/self-consistency-clause-algebra-audit.8v6ldx`; its fresh absolute build
is `/tmp/pts-rk-clause-algebra-fresh.VzOGFg`, pristine tree
`/tmp/pts-rk-clause-algebra-pristine.9iHVj8`, and inner archive `audit.XVWhLK`.
The fresh compile passed at 07:04:08–07:09:41 UTC (333 seconds): all 104
compiled modules map to exact sources, with exactly 676 closed-assumption
reports. Complete recursive VM-enabled kernel checking passed at
07:09:41–07:16:08 UTC (387 seconds). Its full raw inventory equals freshly
built pristine upstream: only the already inherited
`Stdlib.Logic.FunctionalExtensionality.functional_extensionality_dep`, with
no unsafe categories. All final original-kernel/frozen-ZFC, source,
registration and driver gates passed by 07:16:18 UTC. Inner audit execution
and archive exits are both 0. This remains a scoped dependency-closure audit,
not a rerun of the repository-wide CI, the old full aggregate, or Agda.

Snapshot source stability, source-input archival, and final live Rocq/Dune
hashes pass at 07:16:18–07:16:19 UTC. The outer wrapper then exits **1** at its
private copied-index byte-equality check. That failure is retained verbatim:
it is not relabelled a successful wrapper run, and no existing check was
removed or weakened. The proof audit had already completed independently.

## Private-index diagnosis and remaining preservation checks

The following supplemental checks were run separately, with exact scripts,
commands, times, exits and output retained under `isolation.7i8CSX`:

```sh
bash docs/direct-r-handoff/verification/self-consistency-clause-algebra-2026-10-24/VERIFY-OUTER-COPY.sh \
  /tmp/pts-rk-clause-algebra-snapshot.d2sg34/docs/direct-r-handoff/verification/self-consistency-clause-algebra-2026-10-24/audit.XVWhLK \
  /Users/akuklev/air/pts-rk/docs/direct-r-handoff/verification/self-consistency-clause-algebra-2026-10-24/isolation.7i8CSX/audit.XVWhLK
bash docs/direct-r-handoff/verification/self-consistency-clause-algebra-2026-10-24/CHECK-ISOLATED-INDEX.sh \
  /Users/akuklev/air/pts-rk/docs/direct-r-handoff/verification/self-consistency-clause-algebra-2026-10-24/isolation.7i8CSX \
  /tmp/pts-rk-clause-algebra-snapshot.d2sg34
```

Outer archive `diff -r` exits 0. Index checks pass at 07:18:15–07:18:17 UTC:
the private index's 11,484 entries and all entry flags are unchanged; the
original live index is byte-identical to its pre-run copy (SHA256
`31cde1dd345cd54874abd40d00cc575ebf81c38e9aeaf80951f99bb991f206b0`).
All original baseline entries and the cached diff are preserved. The exact
426 independent empty-blob additions since the original baseline are
inventoried separately; they were already present before this isolated run.

`INDEX-DELTA.py`, copied and executed with its exact command in
`index-diagnosis`, additionally parses both observed version-3 SHA-1 indexes
and checks their trailing checksums. Only stat-cache fields on 619 entries
and the resulting trailing checksum differ. Object IDs, modes, flags,
names, padding, header, and the complete TREE extension are byte-identical.
The full changed-path inventory and field counts are retained. Thus the
failed private-byte gate is a diagnosed metadata refresh, not an alteration
of proof inputs or the original index. It remains a failed outer gate;
the independent proof audit and supplemental preservation checks remain
separate successful results. No redundant kernel rerun was performed.

## Roadmap PDF and final handoff

```sh
bash docs/direct-r-handoff/verification/self-consistency-clause-algebra-2026-10-24/NOTE.sh
```

The first note build/inspection passes at 06:52:02–06:52:08 UTC, archived as
`note.g1Ehj0`; scratch `/tmp/pts-rk-clause-algebra-note.kcZ7tq`, TeX output
`/tmp/pts-rk-consistency-note.dnw21y`. The final build passes at
06:59:15–06:59:20 and inspection at 06:59:20–06:59:21 UTC, both exit 0,
after explicitly qualifying original-typing coverage by well-formed
contexts. Final scratch `/tmp/pts-rk-clause-algebra-note.gRnsit`, TeX output
`/tmp/pts-rk-consistency-note.IeqkkN`, archive `note.gEr0xm`.

Both outputs have 12 nonempty pages, six links, required text/mathematics,
and successful all-page rendering. Pages 1/7/10/11/12 were visually reviewed;
final page 11 was reviewed again, while final pages 1/7/10/12 are byte-identical
to their earlier reviewed renderings. The final source/PDF hashes match.
Archives retain single byte-exact log/script copies (checked with `cmp`),
not rendered-image caches or duplicate PDFs. The archival command is:

```sh
set -euo pipefail
note_archive=$(mktemp -d docs/direct-r-handoff/verification/self-consistency-clause-algebra-2026-10-24/note.XXXXXX)
while IFS= read -r note_file; do
  cp "$note_file" "$note_archive/$(basename "$note_file")"
  cmp "$note_file" "$note_archive/$(basename "$note_file")"
done < <(rg --files /tmp/pts-rk-clause-algebra-note.gRnsit -g '!*.png' -g '!text.txt')
cp /tmp/pts-rk-clause-algebra-note.gRnsit/rendered/text.txt "$note_archive/text.txt"
cmp /tmp/pts-rk-clause-algebra-note.gRnsit/rendered/text.txt "$note_archive/text.txt"
cp docs/direct-r-handoff/verification/self-consistency-clause-algebra-2026-10-24/NOTE.sh "$note_archive/NOTE.sh"
shasum -a 256 -c "$note_archive/inputs.sha256"
shasum -a 256 -c "$note_archive/outputs.sha256"
for note_page in 1 7 10 12; do
  cmp "/tmp/pts-rk-clause-algebra-note.kcZ7tq/rendered/page-$note_page.png" "/tmp/pts-rk-clause-algebra-note.gRnsit/rendered/page-$note_page.png"
done
```

The earlier archive uses the same copy/hash commands with the earlier
scratch directory and no final rendering-comparison loop. Both archival
commands exit 0. The README links the isolated audit with its retained
wrapper caveat. STATE, DECISIONS, BUILD and EVIDENCE record actual proof and
verification status, preserving the concurrent combinatory handoff.

The next mathematical goal is internal source agreement and actual negative
semantic branches, with independent operational resources. The positive
guarded family, conditional All adapters and native standard compiler do not
complete those obligations or establish internal consistency. No commit,
push, index restoration, cleanup or full repository CI rerun was requested
or performed.

Final root checks pass at 07:22:43–07:22:44 UTC, exit 0. Authored scoped
whitespace, all frozen proof hashes, all live Rocq/Dune hashes, final note
input/output hashes, cached diff and pre-run index entries match. HEAD is
unchanged; the live index still has the exact pre-run SHA256 quoted above.
Exact commands (from the repository root, under `set -euo pipefail`):

```sh
env GIT_OPTIONAL_LOCKS=0 git diff --check -- \
  theories/self_consistency/ClauseDictionaryInterface.v \
  theories/self_consistency/GuardedClauseAlgebra.v \
  theories/self_consistency/CheckerProofRealization.v \
  theories/self_consistency/ClauseAlgebraAudit.v \
  theories/self_consistency/dune theories/self_consistency/Audit.v \
  theories/self_consistency/README.md theories/self_consistency/DIRECT_ROADMAP.tex \
  theories/self_consistency/EVIDENCE.md docs/direct-r-handoff/STATE.md \
  docs/direct-r-handoff/DECISIONS.md docs/direct-r-handoff/BUILD.md \
  docs/direct-r-handoff/verification/self-consistency-clause-algebra-2026-10-24/COMMANDS.md
shasum -a 256 -c docs/direct-r-handoff/verification/self-consistency-clause-algebra-2026-10-24/frozen-sources.sha256
shasum -a 256 -c docs/direct-r-handoff/verification/self-consistency-clause-algebra-2026-10-24/note.gEr0xm/inputs.sha256
shasum -a 256 -c docs/direct-r-handoff/verification/self-consistency-clause-algebra-2026-10-24/note.gEr0xm/outputs.sha256
shasum -a 256 -c docs/direct-r-handoff/verification/self-consistency-clause-algebra-2026-10-24/isolation.7i8CSX/live-rocq.sha256 | tail -n 4
env GIT_OPTIONAL_LOCKS=0 git diff --cached --binary | cmp docs/direct-r-handoff/verification/self-consistency-clause-algebra-2026-10-24/baseline/index.diff -
env GIT_OPTIONAL_LOCKS=0 git ls-files --stage | cmp docs/direct-r-handoff/verification/self-consistency-clause-algebra-2026-10-24/isolation.7i8CSX/live-index-before.txt -
env GIT_OPTIONAL_LOCKS=0 git rev-parse HEAD
shasum -a 256 .git/index
```
