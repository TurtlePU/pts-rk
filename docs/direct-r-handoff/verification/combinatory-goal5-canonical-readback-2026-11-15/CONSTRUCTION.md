# Canonical readback and successful-worker coherence

**Step 2 remains active and unfinished.** Two modules settle the next two
experiments without changing the original producer, checker, PTS or A/C/J.
No source-admission theorem or actual EA deduction is added.

`PositiveNormalizationReadback.readback_accepted` computes a full annotated
normal form from every accepted positive certificate. It also constructs an
accepted expansion-free certificate for that form and bounds its nodes by
the original certificate's serialized size. `readback_unique` gives agreement
for two accepted certificates of the same raw term. The proof uses the literal
deterministic head step, not confluence, typing, type stability or native
normalization. Readback commutes with every original renaming.

`PositiveNormalizationReadbackWorkers` defines partial application and
substitution on normal forms. Its base application permits neutral heads and
rejects lambdas; a successor stage uses the preceding substitution worker.
Every successful original application/substitution run factors through these
operations at the same stage. Consequently, successful runs on different raw
inputs with equal full readbacks have equal result readbacks. This is the
stronger cross-input property needed for application congruence, not just
uniqueness for two certificates of an identical raw input.

The factorization is forward only. It does not infer successful original
execution from successful normal-form execution: the original certificates
also check arguments and annotations that disappear from the result. Those
checks remain premises and are neither removed nor supplied by native
normalization. The proof uses the existing partial-safety theorem to establish
that an atomic returned certificate reads back to a non-lambda. It uses no
qualitative source-admission or subject-reduction theorem.

The next experiment is simultaneous normal-form evidence for terms, their
types, and typed equalities. Literal product components could replace general
joins in grade comparisons. It must construct all evidence from all sixteen
original source rules, retain annotations and normalization obligations, and
bound its witnesses and operations in original binary source length. Any
auxiliary judgment must be proved to cover the original source; it cannot
replace the original target typing relation or assume normalization of types.
Only that complete construction can close the original-source supplied-tower
contract. Actual independent EA bounded-soundness and literal fully relativized
`C^(2S)` deduction data still remain after that contract.

[Fresh verification](CHECKS.md) covers the complete dependency closure of the
two additions and compares its recursive kernel assumptions with freshly
compiled pristine upstream. All 2,571 prior proof files remain byte-for-byte.
