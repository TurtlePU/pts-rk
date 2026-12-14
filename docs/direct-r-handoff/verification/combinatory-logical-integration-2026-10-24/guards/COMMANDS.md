# Literal QIIRT K/P instantiation — 24 October 2026

New source: `theories/CombinatoryLogic-rk/agda/CombinatoryLogical.agda`
(231 lines). No pre-existing proof source, aggregate, paper, or build driver
was edited by this worker. The dirty 83-module baseline is preserved.

## Checked result

`instantiateAp` and `instantiate-type` construct application of any substituted
dependent product, returning the type induced by extending the substitution.
They use the existing category/comprehension equations and canonical lifting.

`KInstance` accepts arbitrary context/ranks and ordinary typed arguments
`A : U_a`, `B : U_b`, `x : El A`, `y : El B`. It constructs all four Ap
certificates, derives the exact result-type guard, and invokes the literal
`beta-K` equation. The result equals x in the entire typed fibre, not only
after projecting the subject. Public wrappers are `applyK` and `applyK-beta`.

`PInstance` accepts `A : U_a` and `B : Pi (El A) (U_b)`. It constructs both
atom applications, the weakened family application to the fresh variable,
and every guard needed by literal `beta-P`. The result is a universe code
whose decoding equals the corresponding dependent product. Public wrappers
are `applyP`, `productFamily` and `applyP-beta`.

No desired output typing, computational guard, product injectivity or
arbitrary Ap uniqueness is assumed. The only inputs are ordinary typing
paths of the arguments. These are paths in the independent QIIRT; they are
not new equations, definitional beta computation, a native interpretation,
dependent completeness, or the S logical beta-guard theorem.

The public excerpt is delimited by `BEGINLOGICALINTERFACE` and
`ENDLOGICALINTERFACE`. Original `Combinatory`, `SCoherence`, `SCanonical` and
`CombinatoryApplication` remain unchanged.

## Exact worker checks

Scratch: `/tmp/pts-rk-combinatory-logical.xx8qRX`.
The immutable `CHECK.sh` copies all sources into a new attempt directory,
records their hashes, and isolates `AGDA_DIR` and `XDG_DATA_HOME`. Every
attempt uses `--safe --no-default-libraries --ignore-interfaces` and a
2 GiB heap cap, with Cubical mode supplied by source pragmas.

Toolchain: Agda 2.8.0-3d04bac; Cubical v0.9 at
b150186d2544e7efeddd31e5d14a8b9ecbb100f7. Expanded commands, immutable
per-attempt driver copies, versions, UTC times, numeric exits, checker logs
and attempted source snapshots are archived. No interfaces or caches.

| Attempt | UTC start–end | Exit | Result |
| --- | --- | --- | --- |
| 01 | 06:31:13–06:31:39 | 42 | Unsolved context metas on unannotated substituted atom heads. |
| 02 | 06:32:16–06:32:37 | 0 | Both general K/P instantiations, after explicit `h : Tm Γ`. |
| 03-final | 06:34:39–06:35:02 | 0 | Final typed-fibre K equality and public wrappers; zero warnings. |

Fresh repeat command, using a previously unused attempt name:

```sh
bash /tmp/pts-rk-combinatory-logical.xx8qRX/CHECK.sh 04-repeat
```

Final source SHA256:
`c2b95676d04ba9e268368c96d2fa8d17967891f511d79a15c00a4e0e85c3b568`.
`git diff --no-index --check /dev/null` produces no whitespace diagnostics
(exit 1 denotes the new-file diff). Aggregate checking belongs to the parent.

## Remaining S endpoint coherence

A read-only extension check identifies a precise next obligation. Generic
`instantiateAp` can construct the canonical six-argument S spine and its
dependent output type. To discharge literal `beta-S`, additionally identify
the source codomain `El c Cxy` reindexed along the prefix-plus-(x,gx)
comprehension substitution with `Template.Six.body` reindexed along the
full A/B/C/f/g/x substitution. This is a naturality square for two successive
applications of C, with dependent annotations.

`mapAp`/`app-natural` and the comprehension equations supply components, but
the two application certificates still need explicit dependent parameter
transport/coherence. Uniqueness proved in the native normal model does not
automatically establish uniqueness in the independent QIIRT. No S endpoint
lemma or partial S implementation is added or claimed here; no separate
compiler attempt was run for this read-only investigation.
