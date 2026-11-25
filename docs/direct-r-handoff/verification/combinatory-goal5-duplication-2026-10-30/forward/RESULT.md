# Native duplication forward validity

The new `ResourceAnalysisDuplicateForwardTypes.v` and `ResourceAnalysisDuplicateForward.v` preserve the exact accepted Native input frame and actual residual programs. All programs inhabit the original annotated PTS typing judgment.

- `guard output` feeds the constructed source/output Analysis graph into its accepted general guard, deriving Can2 of the actual residual evaluation.
- `forward` derives Valid(input_residual) → Valid(output_residual).
- `head` derives Valid(output_residual) → Type.Valid(true,F), for F=[A]⇒([B]⇒R).

Each public complete type is sorted at U13. Public `_type`, `_typed`, and `_type_sorted` declarations accompany each program. The nine leaves `programs`, their actually derived `program_guards`, and `residual_arguments` are exposed. Three type guards consume independently constructed GenF/GenA/GenB, two Analysis guards consume the supplied distinct same-u children, and four comparison guards consume their literal independent traces. There is no Expr.Gen, self-comparison truth, endpoint Analysis or output-validity premise hidden in these programs. The endpoints themselves are constructed by the accepted Native assembler.

Acceptance: type companion04 exit0/103.243s/two CLOSED reports; main05 result recorded exactly in the manifest (three CLOSED). The first two attempts failed only because a bool binder annotation was omitted. Combined03 reached the final installation proof but hit the unchanged180-second cap; its exact log is retained. The source was split at the completed type proofs, without altering program statements or computations. Both final checks use the original pinned compiler and180-second limit. Main installation uses actual typing substitution/application and forward beta subject reduction, not a changed checker or assumed source typing.

All91 supplied dependency source hashes and both compiled/live candidate hashes were checked at freeze. Exact scripts, commands, versions, source variants, per-stage results, failures and timeout are retained. This is incremental acceptance pending the coordinated fresh/kernel/pristine audit. No preexisting proof source or Dune file was changed by this worker.

Boundary: inverse validity still needs the two derived domain-type truths and actual diagonal comparison truth, and arbitrary endpoint graph inversion is a different theorem. No consistency, general normalization, arbitrary history independence or parser-totality claim follows from this fixed native constructor slice.
