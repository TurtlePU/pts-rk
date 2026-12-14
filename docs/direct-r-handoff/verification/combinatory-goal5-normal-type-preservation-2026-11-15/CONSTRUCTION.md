# Normal-type renaming, weakening and classifier extraction

**Step 2 remains active and unfinished.** Four modules complete the structural
transport needed by the auxiliary normal-type experiment. They do not prove
substitution preservation, original-source admission, the supplied-tower bound
or an actual EA deduction.

`NormalFormRenaming` proves exact renaming equations for partial normal-form
replacement, application and substitution, including failure. No normality or
typing premise is needed. `NormalizedTypeStructure` defines finite data size,
extracts actual context well-formedness and declaration typing, and proves
strict size decrease for extracted domain classifiers.

`NormalizedTypeRenaming` uses that decrease to construct renaming and weakening
of actual auxiliary typing data. `NormalizedTypeClassifier` constructs a type's
sort classifier, including context lookup through every enclosing shift, and
the selected-variable classifier across arbitrary binder depth. These proofs
use the original sort law `U_i : U_0`. No source rule is changed.

## Substitution-success gate

The auxiliary application's stored equality is
`subst_nf a B U = Some C`. After replacing a different variable, constructing
the new application data requires `subst_nf a B' U' = Some C'`.
The existing substitution-naturality theorem identifies the results only if
this new call succeeds. It does not establish success. The application's grade
`a` can exceed the replacement domain grade, so an appeal to admission at `a`
is not justified by the proposed rank induction.

Resolve this gate before adding more auxiliary typing infrastructure. One
possible test is forward preservation of weak readback through an original
annotated beta step, with an explicit quantitative bound. Only after proving
that result should a weaker type-computation representation be considered.
Weak readback success still does not admit the original strong worker, whose
discarded fields require certificates. All sixteen source rules, preservation,
strong admission and original-source bounds remain obligations.

The endpoint remains actual `ElementaryArithmetic.derives []` data for bounded
soundness and literal fully relativized `C^(2S)`. This checkpoint does not alter
A, C, J, the original PTS, source checker, producer or note/PDF.

[Fresh verification](CHECKS.md) covers 29 explicit declarations, 117 closed
reports, 40 canonical sources and 41 objects. All 2,578 previous proof files
remain unchanged; four additions give 2,582. No commit or push.
