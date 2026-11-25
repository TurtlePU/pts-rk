# Bounded forward readback transport

**Step 2 remains active and unfinished.** Eight modules prove the untyped
transport result proposed at the preceding checkpoint. They retain the original
annotated terms and beta reduction. They do not prove auxiliary typing
substitution, all-source admission, the original-source supplied-tower estimate
or actual EA deductions.

## Checked transport

`StandardReduction` defines finite standard-reduction data: a head path followed
by structural descent, including both binder annotations and bodies. Endpoints
need not be normal. Renaming preserves its step count. Simultaneous replacement
has count at most the old count plus target-node count times replacement count.
`StandardReductionSteps.after_step` extends this data through every existing
seven-constructor `StepCode`, returning actual data with count at most
`1 + nodes(written_source) * old_count`.

The construction adapts the inductive standardization argument in
[Kashima, A Proof of the Standardization Theorem in Lambda-Calculus](https://www.is.c.titech.ac.jp/~kashima/pub/C-145.pdf),
including its normal-order pullback idea. The repository proves the annotated
version and the displayed bounds; the paper is not a formal premise.

`StandardReductionNormal.progress` removes exactly one step when its endpoint
is normal. `normal_target_exec` derives success of the existing deterministic
`RkEval.normalize` with the supplied count as fuel. `StandardReductionPullback`
moves a target normal-order step to the source and returns an actual residual
standard witness with count at most `1 + nodes(target) * old_count`.
`StandardReductionForward` then proves that the original normal-order fuel
suffices after any original beta reduction. No confluence, typing preservation
or type-normalization theorem supplies these results.

`StandardReadback` translates between this data and the existing weak readback
scripts, preserving the exact number of expansions. `ReadbackScriptBounds`
prunes only the unchecked proof fields in head-step witnesses. The readback
and expansion count are unchanged; original strong acceptance need not be
preserved. An actual successful pruned script for t has serialized size at most

```
(8 * nodes(t)) ^ (3 ^ expansion_count).
```

The proof uses the quadratic node bound for one original beta step and a direct
induction on scripts. It does not place the current expanded input in a tower
height. `ReadbackTransport.finished_script` supplies a bounded actual script
from a successful finite evaluation. Its `forward` theorem states:

```
readN t d = Some N  and  t ->beta* u
  imply existence of e with
    readN u e = Some N,
    expansions(e) <= expansions(d),
    code_size(encodeN(e)) <= (8 * nodes(u)) ^ (3 ^ expansions(d)).
```

The serialized-input corollary bounds the old expansion count by the old
script's code size. These are weak readback witnesses, not original accepted
strong certificates. The original checker, source predicate and producer are
unchanged.

## Next use and remaining limits

Use forward transport to prove existence in the dependent substitution
naturality square. The old algebra only compared results after assuming that
the reordered stage-indexed substitution succeeded. A replaced old readback
already supplies a normal form for the common raw expression; the recomputed
normal domain/body and argument yield a reduct of that expression. The new
forward theorem can supply its readback without calling admission at a grade
larger than the current replacement grade. Formalize this exact square before
changing the auxiliary typing representation.

Then revise only the newly introduced auxiliary application's computation
field if justified, retaining raw annotations, strong argument certificates and
actual domain/codomain/result classifiers. Construct preservation and strong
admission; prove coverage of all sixteen original source rules. The new local
script bound must still be composed with those operations in the original
binary source length. Bounds for intermediate standard witnesses used by an EA
formalization also need their own composition argument. Native existential
witnesses and fuel theorems do not constitute an object-language EA deduction.

The step-2 endpoint remains actual `ElementaryArithmetic.derives []` data for
bounded soundness and literal fully relativized `C^(2S)`. A/C/J, original PTS
rules, note/PDF and CI are unchanged. [Fresh verification](CHECKS.md) covers
90 explicit declarations, 131 closed reports, 36 sources and 37 objects.
All 2,582 previous proof files are preserved; eight additions give 2,590.
