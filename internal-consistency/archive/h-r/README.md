# Archived edition through H and R

[Read the paper (PDF)](Internal-consistency.pdf) · [Editable manuscript](Internal-consistency.tex) · [Check the proofs](../../../theories/internal_consistency/README.md)

The paper constructs a closed annotated PTS-rk witness at a finite-diagram interpretation of the consistency assertion. [Witness.v](../../../theories/internal_consistency/rocq/FiniteReflection/Witness.v) gives its term and typing derivation. [Use.v](../../../theories/internal_consistency/rocq/FiniteReflection/Use.v) shows how a purported accepting trace for a derivation of falsity refutes the type of this same term. The construction is stated with classical double-negation elimination in the metatheory. The formal artifact gives the witness by definition and proves its typing; the fully expanded term has yet to be exported.

The badges in the PDF jump to the numbered Rocq declarations and complete proofs in Appendix A. The PDF also contains an attachment, `Rocq-sources.zip`, with the 25 source files cited by the badges. The [source pins](../../badge-sources.json) map the paths in the attachment to the files in this checkout.

## Rebuild the paper

From the repository root, run:

```sh
bash internal-consistency/build.sh --archived
```

The build requires Python 3, LuaLaTeX, latexmk, Biber, minted and the LaTeX packages imported by the bundled class and preamble. It checks all 32 verbatim extracts, typesets the paper, verifies the 57 PDF links to 50 Rocq declarations and compares the embedded archive to the source files.

The separate [companion typechecker](https://github.com/TurtlePU/pts-rk/pull/7) checks annotated PTS-rk terms by normalizing substitution.
