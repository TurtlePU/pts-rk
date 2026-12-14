# Direct interpretations of arithmetic R

The [LaTeX-Markdown exposition](README.tex) and [compiled PDF](README.pdf)
describe the shared infrastructure, its theorem contracts, crucial proof
steps, and verification boundaries. Each child development has its own
exposition and PDF.

The parent directory is shared infrastructure; `relational/` and `functional/`
are separate Rocq libraries. Neither interpretation imports the other.
The original `PTSrk` kernel remains unchanged in the parent directory.
See the [source map](../README.md) and [repository overview](../../README.md).

| Directory | Rocq library | Contents |
| --- | --- | --- |
| This directory | `Interpretation_of_R` | Annotated term builders, native checker, structural and negative logic, telescopes, finite tables and selector certificates, shared source countermodel |
| `relational/` | `Interpretation_of_R.relational` | Unary carrier, relational syntax/translation/deduction, all axiom schemes, ground correctness, nonfaithfulness, completed Theorem 4 |
| `functional/` | `Interpretation_of_R.functional` | Four-constructor carrier, certified observations, completed Theorem 7 and effective original-PTS witnesses |

## Independent build and assumption audits

From the repository root, in the configured Rocq/Equations switch:

```sh
dune build @theories/Interpretation_of_R/relational/audit
dune build @theories/Interpretation_of_R/functional/audit
```

Each target depends only on its own interpretation, the shared library and the
original kernel. Use a fresh `--build-dir` to execute `Print Assumptions` again;
an incremental successful command may reuse previous audit output.
`bash tools/check-local-ci.sh` also checks pristine upstream and all existing
development stages. The external [set-model development](../ZFC_model/README.md) remains separate in
`theories/ZFC_model/` and is not a dependency of either interpretation.

The old `From PTSrk Require Import DirectR...` imports have been replaced by
the corresponding library imports. Module basenames and theorem names remain
unchanged, except extracted common definitions now live in `CommonCodes`,
`Iterations`, `FiniteCertificates`, and `Structural.arrow_beta`.
Functional `Codes` includes the shared builders; it does not redefine the PTS.
See the [live handoff STATE](../../docs/direct-r-handoff/STATE.md) for exact build evidence and remaining obligations.

The [relational](../OrderedSemiring/README.md) and [functional](../OrderedSemiringFunctional/README.md) ordered-semiring developments also use this library.
