# Rocq developments

Run all commands below from the repository root in the
[documented toolchain](../docs/DirectR-CI.md).

## Original kernel

Library `PTSrk` contains the following modules.

- `Syntax`, `Context`: scoped, annotated terms and contexts.
- `AbstractRewriting`, `Congruence`, `Reduction`, `Confluence`, `DefEq`:
  beta reduction and conversion.
- `Typing`, `Inversions`, `Preservation`: original PTS typing and metatheory.
- `SN`, `Ranks`: strong normalization and the rank-sort instance.

The current upstream kernel lives in [PTS](PTS/) and [Lib](Lib/), with the rank
instance in [Ranks.v](Ranks.v). The flat modules, including `PTSrk.Syntax` and
`PTSrk.Typing`, expose the same declarations for existing proof libraries.
Their imports preserve the original notation and implicit arguments.

## Separate developments

The [development expositions](../docs/developments/README.md) provide
README.tex sources and compiled PDFs for the finished AI-assisted developments.
The reference set-model exposition is stored outside its frozen source
directory; BZC is ongoing and the self-interpreter has its separate
[research note](../PTS-rk_self_interpreter.tex).

| Folder | Library | Audit target |
| --- | --- | --- |
| [Interpretation_of_R](Interpretation_of_R/README.md) | `Interpretation_of_R` (shared) | Used by both independent interpretation audits |
| [relational](Interpretation_of_R/relational/README.md) | `Interpretation_of_R.relational` | `@theories/Interpretation_of_R/relational/audit` |
| [functional](Interpretation_of_R/functional/README.md) | `Interpretation_of_R.functional` | `@theories/Interpretation_of_R/functional/audit` |
| [OrderedSemiring](OrderedSemiring/README.md) | `OrderedSemiring` | `@theories/OrderedSemiring/audit` |
| [OrderedSemiringFunctional](OrderedSemiringFunctional/README.md) | `OrderedSemiringFunctional` | `@theories/OrderedSemiringFunctional/audit` |
| [ExplicitPTS](../explicit/README.md) | `PTSrk.ExplicitPTS` | `@theories/ExplicitPTS/audit` |
| [internal_consistency](internal_consistency/README.md) | Standalone kernel and constructive witness | `make -C theories/internal_consistency check` |
| [ZFC_model](ZFC_model/README.md) | `PTSrkModel` | `@theories/ZFC_model/audit` |
| [NormalizationComplexity](NormalizationComplexity/README.md) | `PTSrk.NormalizationComplexity` | `@theories/NormalizationComplexity/audit` |
| [Cumulative](../cumulative/README.md) | `PTSrk.Cumulative` | `bash cumulative/check.sh` |
| [CombinatoryLogic-rk](CombinatoryLogic-rk/README.md) | `PTSrk.Combinatory` | `@theories/CombinatoryLogic-rk/audit` |
| [self_interpreter](self_interpreter/README.md) | `PTSrk.SelfInterpreter` | `@theories/self_interpreter/audit` |
| [self_consistency](self_consistency/README.md) | `PTSrk.SelfConsistency` | `@theories/self_consistency/audit` |

Each folder has its own Dune theory stanza. Both arithmetic interpretations
depend on the shared arithmetic library and kernel, not on one another or
the set model. The set model additionally uses normalization-complexity
infrastructure and the pinned vendored `ZFC` theory.

```sh
dune build theories/Ranks.vo
dune build
```

Import names are stable despite the physical moves, for example:

```coq
From PTSrk Require Import Syntax Typing Ranks.
From Interpretation_of_R.relational Require Import DirectRTheorem4.
From Interpretation_of_R.functional Require Import DirectRTheorem7.
From PTSrkModel Require Import ModelSoundness.
From PTSrk.NormalizationComplexity Require Import Normalization.
```

See the [repository README](../README.md) and
[live handoff](../docs/direct-r-handoff/STATE.md) for result boundaries and evidence.
