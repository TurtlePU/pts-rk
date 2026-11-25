# Stage 1: exact arithmetic source and full translation bounds

Both remaining stage-1 obligations are implemented. Internal consistency,
bounded EA soundness, the specified interpretation J, and the final PTS/MM0
term remain later stages. [Verification](CHECKS.md) covers this construction.

## The original source and measured translation

The source remains the independent sixteen-rule `ExplicitJudgments` calculus,
with all dependent equality rules and all original annotations. Its existing
`ExplicitProofChecker` and `ProofBinaryCodec` determine acceptance and input
length. No checker relation replaces original `Typing.typ`.

`ExplicitSourceRoundtrip.reconstruction_quote` proves exact reconstruction of
every accepted tree, including every rule field and premise. The sole edit to
an existing proof file replaces reconstruction proof search by the sixteen
direct constructors. The previous transparent proof inserted redundant
conversion/symmetry/classifier copies; the acceptance predicate is unchanged.

Rank support is collected from that original tree before compilation.
Compression, support extraction and the executable relabeler have exact data
agreement proofs. Costed certificate workers include binder shifts,
substitution, classifier scans, context lookup, endpoint construction and
equality transport. The compiler covers all sixteen rules.

For original binary length L, `ExplicitTranslationExecution` proves:

| Actual result or operation | Bound |
| --- | --- |
| Compiled structural mass | `tower(3*L,L+32)` |
| Literal certificate ranks | `L+1` |
| Subject encoding size | `4*(L+1)^2` |
| Full translation work | `tower(4*L+10,L+96)` |

Translation work includes the original numerical decoder, reconstruction,
source support collection, distinct-label counting, source-data erasure,
relabeling and compilation. The simple numerical conversion is linear in the
numeric input and is absorbed using its binary length bound. These are the
documented constructor/word-operation costs, not bit-machine simulation.
Acceptance is the translation's premise; a redundant Boolean recheck is not
charged as a translation stage.

`ExplicitTranslationResources.binary_source_input` bounds the actual output's
source input by `tower(3*L+3,L+32)`. `all_resources` bounds translation work plus
the positive producer's recorded resources and encoded history by
`tower(19*(L+1)^3+151,2)`. The supplied-tower and fixed-small-input results are
instantiated for the actual input p. These native theorems do not themselves
constitute object-language EA deductions or a bit-runtime bound.

The output check and matching theorem is stated for the compressed context,
subject and type. At Bottom, `SortRenaming.relabel_bottom` and
`RankCompression.compress_zero` preserve the literal target. General accepted
judgments, rather than only the externally empty Bottom case, are covered.

## Literal arithmetic checker

`ArithmeticCheckerRules.program` contains 81 arithmetic clauses: canonical
number and code constructors, annotated scope, cutoff renaming, capture-avoiding
substitution, context lookup with every enclosing shift, maximum, all sixteen
source rules, premise lists, proof trees, the original binary codec and root
queries. There is no native checker, decoder, substitution or typing oracle
inside a clause. The auxiliary tree pairing is `32+(x+y)^2+x`; the binary
clauses explicitly relate it to the existing numerical proof encoding.

A computation is a finite table of encoded calls. A row satisfies one literal
clause and cites only earlier rows. `ArithmeticTableDigits` expresses table
entries using addition, multiplication and exponentiation graphs.
`ArithmeticClauseFormula` existentially binds every clause-local variable.
`ArithmeticCheckerSoundness.opcode_sound` verifies all clauses, and
`ArithmeticCheckerCoverage` constructs their computations from arbitrary
accepted source trees. Both numerical root queries have exact standard
equivalence with `ExplicitBinaryProofs`.

`ArithmeticCheckerArithmetization` fixes:

* `BottomPredicate`: the functional arithmetic formula for that finite program;
* `A`: its literal predicate-only, variable-bounded trace formula;
* `C := All (All (Not (embed A)))`.

A has exactly the permitted free-variable scope: w at index 0 and p at index 1.
All table, row, local and arithmetic-intermediate witnesses are bounded by w.
`A_exact` proves `exists w, A(p,w)` iff the original numerical Bottom checker
returns true. `proof_trace_exact` separately establishes general proof coverage.
`A_scope`, `C_closed` and `C_bounded_matrix` make the syntactic Pi1 claim
explicit. No normalization evidence occurs in A.

`ElementaryArithmetic` is an independent first-order deduction type, with
ordinary equality and classical logical rules, the ten arithmetic schemes,
and bounded induction. These object-language axioms are constructors, not Rocq
axioms. Graph elimination and trace flattening produce actual deduction data.
`checker_trace_closed_deduction` has empty hypotheses and proves the universal
closure of `A(p,w) -> BottomPredicate(p)` in this calculus. It does not obtain
a deduction by assuming the standard-model correctness theorem. The separate
standard-model soundness theorem names its classical logical premise explicitly;
the checker deduction does not use that premise.

## Next stage

The next mathematical test is bounded type transport in EA: selected-variable
lookup, lambda/application classifier bounds, context conversion, classifier
formation, product injectivity and type stability. Its induction predicates
must bound the witnesses actually constructed. Then derive soundness under
the supplied tower, the exact relativized C, transfer to first-order H, and
implement the previously specified J. The native alternative remains supported
but its admission/comparison theorems are not prerequisites of this route.
