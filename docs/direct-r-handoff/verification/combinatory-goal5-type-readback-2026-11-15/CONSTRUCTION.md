# Dependent substitution readback exists

`NormalTypeSubstitutionReadback.naturality_exists` constructs a weak readback
of `B′[u′]` to `C′`, given the old readback of `B[u]` to C and successful
normal-form replacements of B, u and C. The new reordered substitution need
not already be known to succeed. Replacement supplies a readback of the common
raw expression; bounded forward transport supplies the requested witness, with
non-increasing expansion fuel and the explicit serialized-script cap.

This resolves the exact failure of success-conditional naturality. It does not
prove the three input normal-form replacements succeed or admit strong workers.

The auxiliary application constructor now stores that weak readback instead
of a grade-indexed partial-normalizer success equation. The original strong
argument certificate and all classifier fields remain. Uniqueness, normality,
renaming, selected-variable transport and grade views pass again. The four
revised files were introduced during this same active task; their original
versions are preserved. No original source rule or acceptance check changed.

Next prove hereditary substitution on normal forms using rank descent at new
beta redexes, then transport raw typing and prove original strong-worker
admission. Source coverage, resource comparison (including intermediate
witnesses), and actual EA deductions remain open. Continue the active user
request through the actual step-2 endpoint.
