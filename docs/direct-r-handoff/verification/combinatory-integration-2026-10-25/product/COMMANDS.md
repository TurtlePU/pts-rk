# Exact common-interface product law

Frozen source: `theories/CombinatoryLogic-rk/agda/NormalizedModelProductLaw.agda`,
168 lines, SHA256
`fd8349af6869cd18aef61c803f55c886247778e5f5d64e29e2b60a047d44858e`.
This worker changed only that new module and this new evidence directory.
Previous proof bodies, Everything, note and shared handoff documents were
not edited by this worker. No Git index/commit/push operation was issued.

## Checked scope

`Opening` starts with independent normal domain/family/opened records,
original native family typing and the ordinary weakening/variable code paths.
It derives the opened application's original typing, constructs its semantic
`Ap` certificate, and proves beta soundness and a universe guard for **every**
valid opening certificate.

`Product.beta-P` proves the equality of actual decoded `runAp` results with
the semantic dependent product. Both product applications and the opening
application may use any valid certificates. Both decoding guards may be
arbitrary valid paths. Original P typing and beta, native normal uniqueness,
and the checked semantic application soundness derive the equation; no desired
result guard/equality is an input. `result-guard` and `Opening.guard` construct
the necessary universe guards rather than assuming them.

`Literal` specializes weakening to literal `fstS id` and the variable to
literal `sndS id` while the domain record is still independent. `Instance`
then uses the actual decoded domain `El a X pX` and the literal
empty-substitution image of the closed P atom. Its only inputs besides ranks,
context and terms are the ordinary domain universe guard and **any two** valid
P application certificates. The preceding `NormalizedModelProduct.family-guard`
recovers the family's exact type. It publicly exports `certificate`, `guard`,
`result-guard` and `beta-P`, alongside `weakened` and `fresh`.

Thus the exact common-interface guarded P beta equation is now established.
The separate comparison of the older `NormalizedModelBeta.Product.family`
with the opened `ElApp` was investigated but **not accepted**: attempts11–13
were stopped or timed out. None of that extra candidate remains in the live
source. The exact equation above is proved directly and does not rely on that
comparison. No literal full-QIIRT recursor, source adequacy, directly
binder-free normalization or internal consistency result is claimed here.

## Commands and all attempts

Pinned Agda: 2.8.0-3d04bac. Cubical v0.9 commit:
`b150186d2544e7efeddd31e5d14a8b9ecbb100f7`.
Every attempt copies all sources into a separate directory under
`/tmp/pts-rk-product-law.kb6Iir`, records the exact expanded command, source
hashes, UTC start/end, exit status and full log, and isolates configuration/data.
Incremental checks copy dependency interfaces from the accepted98-module
aggregate `/tmp/pts-rk-combinatory-agda.LXHMZd/source`.
All compiler commands use `--safe --no-default-libraries` and `+RTS -M3G -RTS`;
fresh acceptance additionally uses `--ignore-interfaces`. No running copied
source or driver was edited. The final live source exactly matches accepted10.

Driver paths are relative to this evidence directory. All dates are
25 October2026 UTC. `PROBE.sh` takes the named prefix file; each exact prefix
is retained as its attempt's `snapshot.agda`.

| Attempt | Invocation | Result |
| --- | --- | --- |
| 01 | `CHECK.sh 01 incremental` | 12:15:25–12:17:26, exit143: full first candidate stopped. |
| 02 | `CHECK.sh 02 incremental` | 12:17:26–12:18:59, exit143: independent core with specialized derived endpoint stopped. |
| 03 | `PROBE.sh 03 /tmp/pts-rk-product-law.kb6Iir/prefix.agda` | 12:18:59–12:19:02, exit0: native opening and guard helper prefix. |
| 04 | `PROBE.sh 04 /tmp/pts-rk-product-law.kb6Iir/prefix.agda` | 12:19:26–12:19:28, exit0: full independent Opening, certificate and guard. |
| 05 | `PROBE.sh 05 /tmp/pts-rk-product-law.kb6Iir/prefix.agda` | 12:20:06–12:20:09, exit0: product core through result guard. |
| 06 | `CHECK.sh 06 incremental` | 12:20:41–12:21:05, exit0: exact independent product equation. |
| 07 | `CHECK.sh 07 incremental` | 12:21:42–12:22:05, exit0: raw-code/decoding helpers factor the same equation. |
| 08 | `CHECK.sh 08 incremental` | 12:22:52–12:24:33, exit143: direct decoded-domain specialization stopped. |
| 09 | `CHECK.sh 09 incremental` | 12:24:33–12:26:02, exit143: fully explicit ranks in direct specialization, stopped. |
| 10 | `CHECK.sh 10 incremental` | 12:26:02–12:26:25, exit0: full exact literal law via independent-domain Literal layer. |
| 11 | `CHECK.sh 11 incremental` | 12:27:38–12:29:49, exit143: extra old-family adapter stopped. |
| 12 | `CHECK.sh 12 incremental` | 12:29:49–12:31:39, exit143: old-family adapter with generic decoding agreement stopped. |
| 13 | `TIMED.sh 13` | 12:31:39–12:33:09, exit124: generic old-family adapter, explicit90-second timeout. |
| 14 | `TIMED.sh 14` | 12:33:42–12:34:06, exit0: final frozen source, identical to10. |
| 15 | `CHECK.sh 15 fresh` | 12:33:54–12:37:58, exit0: final fresh safe acceptance, zero warnings. |

Exit143 means an explicit SIGTERM, not a compiler proof error or acceptance.
Exit124 means the recorded timeout expired. No stopped candidate is claimed
as verified or mathematically impossible. A requested SIGTERM for06 returned
shell exit1 because that check had already completed successfully; its actual
compiler status remains0. The prefix probe input was extended only between
completed runs; each copied snapshot is immutable.

Final archive command is `bash ARCHIVE.sh 15`. It compares every copied
payload with its original attempt, verifies every entire copied-source
manifest after checking, compares final snapshot with live source, records
compiler/Cubical versions and the final source hash, and verifies the archive
manifest. Interfaces and copied dependency trees are not archived.
Root performs combined integration separately; this worker claims no new
Rocq/MM0/full-repository CI run or assumption report.
