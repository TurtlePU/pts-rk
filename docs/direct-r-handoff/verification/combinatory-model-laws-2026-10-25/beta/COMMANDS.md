# Normal-model application admission and combinator beta laws

New source: `theories/CombinatoryLogic-rk/agda/NormalizedModelBeta.agda`,
308 lines, SHA256
`b4066c30728ca55844f3ac1558a92af71450782180885082640cf01ef2c6d20c`.
Only this module and this evidence directory are owned by this task; all earlier
proof bodies, configuration and aggregate imports are left unchanged.

## Scope

- `typed-guard` derives the whole computed rank/type guard from original typing
  at a normal type. `application-certificate` derives an actual semantic `Ap`
  from original typing of an application of normal subjects, recovering both
  hidden product ranks by native product inversion. No result guard is assumed.
- `K-apply-beta` and `S-apply-beta` are whole normal-model term equalities for
  the public `runAp` operation and **arbitrary valid** application certificates.
  They quantify over all ranks, contexts and arguments. S's two result types
  need not be assumed equal; equality of the computed ranked types follows by
  applying `tyOf` to the subject equality. The underlying beta laws are the
  original annotated native S/K reductions, not weak combinator rewriting.
- `Tree`, `Evaluation`, and `evaluate` give a reusable applicative-tree fold.
  It recursively calls the actual `runAp`, deriving every intermediate `Ap`
  from original `Typ`. `evaluate-typed`, `evaluate-beta`,
  `evaluate-independent`, `evaluate-app` and `evaluate-ranked-beta` establish
  original type preservation, beta invariance, witness independence, agreement
  with any valid semantic application certificate, and full ranked type
  equality. `run` accepts merely truncated original typing with the same
  soundness/type-preservation guarantees.
- `K-beta` and `S-beta` specialize that evaluator to saturated S/K trees.
  Their input is original typing of the complete saturated source, not a
  desired-result equation. S's right-hand-side typing is derived by original
  subject reduction. No intermediate application guards are caller premises.
- `Product` takes only a normal domain `D : Ty Γ a` and a family code
  `B : TmAt Γ (Pi D (U b))`. It constructs source typing, the opened normal
  family, the result's universe guard, the whole-term beta equation and its
  decoded product-type equation `decode-beta`.

The Product family's definition uses the existing native `normalizeProof`
on the opened application. Its identification with the literal QIIRT's
common-interface `ElApp` of the weakened family and last variable is a separate
adapter; it is not silently claimed here. This module is a semantic model law
and an original-typed applicative-tree interpreter, **not** a safe recursor from
the literal QIIRT, its adequacy/completeness proof, a new binder-free native
normalizer, judgmental whole-record beta, or a Church/internal-soundness result.
There are no postulates, unsafe pragmas, changed PTS rules, or new eta law.

## Commands and immutable checks

`CHECK.sh` is the exact driver, called from the repository root as
`bash docs/direct-r-handoff/verification/combinatory-model-laws-2026-10-25/beta/CHECK.sh NN incremental`
or with `fresh` instead. Every invocation copies all Agda sources before
checking, uses its own `AGDA_DIR` and `XDG_DATA_HOME`, records source hashes,
exact expanded compiler command, UTC timestamps, status and complete log, and
checks with `--safe --no-default-libraries` and a 3 GiB heap limit. Fresh checks
add `--ignore-interfaces`; incremental checks copy the preceding 90-module
aggregate's interfaces from `/tmp/pts-rk-combinatory-agda.sA2u0j/source`.
No running driver or copied source is edited. Pinned Agda is
2.8.0-3d04bac; pinned Cubical is v0.9 commit
`b150186d2544e7efeddd31e5d14a8b9ecbb100f7`.

| Attempt | Mode | Scope/result |
| --- | --- | --- |
| 01 | incremental | Exit 0: original-typing admission and normal representative helpers. |
| 02 | incremental | Exit 0: typed applicative evaluator and saturated S/K beta. |
| 03 | incremental | Exit 42: Product's local name `beta` clashed with the existing reduction constructor; no proof claim. |
| 04 | incremental | Exit 0: renamed Product equation; mere-typing evaluator and product decoding beta pass. |
| 05 | incremental | Exit 0: 263-line version including arbitrary-certificate and ranked evaluation laws. |
| 06 | fresh | Exit 0, 11:04:43–11:08:42 UTC (239 s): earlier 263-line source; zero warnings. |
| 07 | incremental | Exit 0: frozen 308-line source including direct arbitrary-certificate K/S path laws. |
| 08 | fresh | Exit 0, 11:06:45–11:10:49 UTC (244 s): final frozen 308-line source; zero warnings. |

`ARCHIVE.sh` copies all eight completed attempt snapshots/logs/status records
byte for byte, omitting interface/source-tree caches. It records tool versions
and final source hash, compares the final snapshot with the live source, and
checks every archived payload with `archive.sha256`. Scratch:
`/tmp/pts-rk-model-beta.82L6yq`. Full repository CI, Rocq and MM0 are not rerun by
this task; the root agent performs the relevant combined aggregate separately.
