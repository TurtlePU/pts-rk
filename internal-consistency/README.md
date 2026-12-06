# A finite-diagram internal consistency proof for PTS-rk

[Read the paper](internal-consisteny.pdf) · [LaTeX source](internal-consisteny.tex) · [Theorem 1 in Rocq](../theories/internal_consistency/rocq/DirectConstructiveWindow/DirectStatement.v) · [Download the certificate](certificate/witness.bin)

Theorem 1 constructs a closed annotated PTS-rk term $t$ and its type $K$. For every proof number and trace that the original checker accepts as a derivation of falsity, the construction gives a closed term of type $K → ⊥$. Applying it to the same $t$ gives a closed term of type $⊥$. The accompanying certificate contains both $t$ (915 bytes) and $K$ (1,015 bytes). Section 7 gives the independent byte-check command. [Formalization](../theories/internal_consistency/README.md)

## Rebuild the paper

From the repository root, run

```sh
bash internal-consistency/build.sh
```

The build requires Python 3, LuaLaTeX, latexmk, Biber, minted and the packages used by the paper’s class and preamble. It checks 34 verbatim Rocq extracts before typesetting. It then verifies all 107 badge links to 106 source declarations and reads the source and certificate attachment back from the finished PDF. The script prints the temporary build directory containing the log.

## Earlier edition

The [archived H/R paper](archive/h-r/Internal-consistency.pdf) and its [LaTeX source](archive/h-r/Internal-consistency.tex) present the earlier proof through set theory and arithmetic. Use `bash internal-consistency/build.sh --archived` to rebuild that edition. [Archived proof and build notes](archive/h-r/README.md)
