# Hereditary substitution and raw preservation

The finite auxiliary typing experiment now has actual substitution and
preservation witnesses. It remains separate from the original source checker.

`NormalTypeEnvironments` constructs binder extension and single substitution
of normal values. Its environment records transformed declaration types and
an old classifier bound whenever a variable image can expose a lambda.
`NormalizedHereditarySubstitution.hereditary` proves successful normal-form
replacement of both subject and type, together with actual auxiliary typing
of the result. If replacement changes a neutral subject into a lambda, it
also returns a bounded classifier for the OLD subject type. The proof recurses
on rank and the finite typing derivation. In an application, the old product
classifier gives strict domain-rank descent; the reordered type computation
uses the already proved readback existence theorem. `single_typed` and
`normal_application` provide the concrete substitution/application exits.

The representation is revised once more to separate raw preservation from
strong admission. Readback fields are weak. Application stores an actual
`typ G U A` for the normal argument U, as well as raw argument typing,
readback, domain/codomain/result classifiers and the result-type readback.
Strong check fields were removed ONLY from these newly introduced auxiliary
rules, not from any original checker or worker. This avoids asking raw
preservation to prove the strong admission which will use preservation.
Every new field must still be constructed from all original source rules.
The five changed auxiliary modules and their previous accepted versions are
recorded in the audit. Existing uniqueness, normality, renaming, classifier
and grade-view proofs pass again with the new fields.

`RawTypeSubstitution` relates typed raw images to typed normal images by
explicit scripts. It constructs raw-subject substitution with normalized
types. Binder extension is explicit; the argument normal-form field supplies
the required typing without a circular preservation assumption.
`NormalizedTypeReduction` uses this theorem at dependent beta and the bounded
forward-readback theorem when an annotation or argument reduces. It preserves
the same literal normal type at all seven ORIGINAL reduction constructors,
then finite paths and successful weak readbacks.

These results use neither the original native subject-reduction/type-stability
proofs nor a source-normalization theorem as proof premises. Imports may still
contain those declarations; the new proof constructions do not invoke them.
No original PTS rule, sixteen-rule source, six-rule checker, strong worker,
A/C/J or producer is changed. This is not yet coverage of all original source
rules, a quantitative original-source bound, or an EA deduction.

## Next: original strong-worker admission

Reuse the ORIGINAL `subN_with/subA_with/subW_with/app_with`, including all
checks of discarded annotations and arguments. Parameterize the substitution
proof by a target normal context, a normal environment for `push U`, typed raw
images for `push u`, and a bounded OLD classifier for the selected declaration.
The raw readback environment is supplied by `single_reads`. Construct this
interface at one binder from actual typing and `readback_preserves`; extend it
under further binders using `sorted_replacement`, `lifted_raw_environment`
and source weakening of the selected classifier. No success premise belongs
in that interface.

Adapt the original mutual worker proof over the finite positive certificate.
`NExpand` uses the now proved auxiliary preservation. Atomic selected variables
return the old classifier. At a newly exposed application, raw substitution
transports the function/argument and hereditary substitution transports the
old product classifier to the target normal context. The product grade is
unchanged and remains bounded by the current worker rank. For an actual lambda,
the auxiliary product view lowers the domain rank, and the next-lower original
substitution worker applies to its raw body. Strong certificates remain the
original output data and must pass the original `checkN`.

After that, construct every auxiliary field and normalization certificate from
all sixteen original source rules. Bound the resulting typing witnesses and
all intermediate standardization/readback operations in ORIGINAL source length
L before constructing actual EA bounded-soundness and fully relativized C
proofs. A native existence theorem or an unclosed per-step size recurrence is
not the step-2 endpoint. Continue the active request without stopping here.
