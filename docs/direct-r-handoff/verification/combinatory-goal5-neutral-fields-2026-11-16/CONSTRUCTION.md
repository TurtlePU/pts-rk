# Complete fields for neutral substitution

The new `NormalizedNeutralSubstitution` retains all five auxiliary typing constructors and their complete metadata. Normal non-lambda images do not introduce beta redexes into normal terms. Their raw and hereditary replacements therefore coincide. Image subject nodes K and image proof fields B have separate budgets, so a new binder does not multiply the accumulated metadata budget.

`bounded_exists` constructs a replacement witness with fields at most B when input fields times K, the target context, and every image witness fit B. The product case extracts its actual normal-domain proof from the body context and recurses on the strictly smaller witness. `actual_fields` uses the proved syntactic field uniqueness to cover every actual output witness.

For single substitution, `single_actual` bounds complete output fields by `max(fields(P)*nodes(u),fields(Pu))`. `hereditary_single_actual` gives the same bound for the literal successful hereditary outputs. `beta_actual` extracts the actual body and argument witnesses from a checked redex and bounds every actual reduct witness by `fields(Predex)*nodes(u)`.

These statements require a normal non-lambda argument. General lambda images, all original-source local field codes and construction work, and actual EA deductions remain open. No original rule, checker, producer, A/C/J or note/PDF changed. Step 2 is not complete.
