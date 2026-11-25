# Auxiliary field structure

**Step 2 remains open.** Five additions preserve all earlier proof files.

- `NormalizedTypingMemoryUnique.unique` proves retained memory, field maxima and constructor counts independent of auxiliary proof/script choices. The output type is generalized during induction; no proof-irrelevance axiom or UIP switch is used.
- `NormalizedFieldStructure.renamed_fields` bounds every witness after arbitrary renaming by the old field and target-context budgets. Context/declaration extraction and weakening preserve the same maximum.
- `NormalizedClassifierFields.classifier_fields` proves every actual classifier witness has no larger fields than its term's typing evidence. Lookup through enclosing binders is included.
- `NormalizedMemoryMetadata.retained_normal` proves all extra Keep payloads beta-normal, while permitting administrative propagation. `quiet_step` shows every memory step from a fully beta-normal memory is administrative and preserves erasure and field maximum.
- `NormalizedMemoryFieldAgreement.exact_fields` identifies memory and auxiliary field maxima exactly. For normal subjects, every memory descendant preserves that same budget.

The original source/checkers, PTS, auxiliary judgments, memory calculus and A/C/J are unchanged. No theorem bounds an arbitrary raw field by its final normal field; that shortcut is false for long identity chains. Substitution can create new beta redexes inside previously normal metadata, so its field simulation and all original-source bounds remain to be proved. [Next design](support/NEXT.md).

The final step-2 endpoint remains actual EA deduction data for bounded soundness and the literal fully relativized C^(2S). Native structure/size theorems do not supply it.
