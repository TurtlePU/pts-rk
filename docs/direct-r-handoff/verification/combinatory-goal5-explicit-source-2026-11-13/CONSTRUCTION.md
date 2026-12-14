# Full explicit-equality source checker and compiler

The source-calculus part of roadmap stage 1 is verified. Stage 1 itself is
**open**: its bounded arithmetic trace formula, quantitative translation bound
and literal interpretation comparison have not been constructed.

`ExplicitJudgments.v` gives independent, Type-valued context, typing and
equality derivations for the full PTSe rules of
[van Doorn–Geuvers–Wiedijk, Figure 3.1](https://florisvandoorn.com/papers/explicitPTS.pdf),
specialized to the original annotated rank PTS. It includes all three dependent
congruences. Typing conversion has exactly its typing and typed-equality
premises; formation of the new classifier is derived. Projection proves
original typing of both equality endpoints and original context well-formedness.
The older contextual typed-step format remains a separate utility.

`ExplicitRuleCodes.v` gives 16 independent rule instances and literal judgments.
`ExplicitProofChecker.v` checks arbitrary raw proof trees, including scope,
contexts, annotations, ranks, explicit conclusions and the complete premise
list. Its recursion budget is raw tree size. `checker_adequacy` covers every
source judgment and every source constructor. Invalid shapes and unknown rules
are rejected independently of soundness or normalization.

`ProofBinaryCodec.v` fixes a prefix-free encoding of the existing 29-tag tree
alphabet: one bit marks a pair; an atom has one marker and five tag bits. A
leading numerical sentinel preserves the whole bit string. The decoder consumes
the complete string. Roundtrip, injectivity, exactness on arbitrary decoded
inputs and malformed-input rejection are proved. For a decoded numerical code
`p` with raw tree `c`, the checked bounds are

```
1 + code_size(c) <= bitlength(p) <= 1 + 6*code_size(c)
2^(bitlength(p)-1) <= p.
```

Sort indices and de Bruijn indices use the existing **binary** natural-number
codec. These bounds measure the original full PTSe tree; they do not measure
the output of the six-rule compiler.

`ExplicitBinaryProofs.v` fixes the numerical proof checker and its closed-Bottom
predicate. Every full PTSe derivation has a checked numerical quotation.

The constructive translation uses four small certificate libraries:

- `CertificateRenaming.v`: executable renaming and weakening of typing and
  raw conversion certificates, with annotation and endpoint preservation.
- `CertificateSubstitution.v`: executable simultaneous substitution of checked
  variable certificates, including lifting under binders.
- `CertificateEqualityOperations.v`: finite witnesses for all congruences and
  pointwise equal substitution; a structural compiler for source equalities.
- `CertificatePackets.v`: actual checked certificates with classifier
  certificates, syntactic product inversion, context conversion and substitution.

`ExplicitCertificateCompiler.compile_typing` and `compile_equal` recurse on
the independent source derivation data. The dependent application case extracts
the product's classifier certificate and substitutes the actual argument
certificate. Binder congruence constructs a context-conversion substitution.
No original-typing search supplies the output. `compiled_checked` preserves
arbitrary positive typing judgments, and `compiled_bottom` preserves the exact
closed Bottom type.

`ExplicitProofReconstruction.recover` reconstructs derivation data from any
accepted raw tree. `translate_number` composes this reconstruction with the
compiler on arbitrary accepted numerical inputs with a specified typing claim.
`numerical_translation_checked` verifies the resulting six-rule certificate.
This is stronger than the earlier existential adequacy projection; it is still
an external certificate transformation, not a native PTS program or an EA proof.

The original calculus, previous proof files, note and PDF are unchanged.
[Checks](CHECKS.md), [interpretation boundary](INTERPRETATION.md) and
[remaining stage-1 obligations](NEXT.md).
