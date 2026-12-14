(** Compatibility interface: the original adjacent-cutoff declarations are transparent specializations of the shared renaming proof. *)
From PTSrk.SelfConsistency Require Import ArithmeticRawReplacementRenamingNodeInputs.
Module ArithmeticRawReplacementNaturalityNodeInputs.
Definition kind := ArithmeticRawReplacementRenamingNodeInputs.kind.
Definition kind_tag := ArithmeticRawReplacementRenamingNodeInputs.kind_tag.
Definition kind_next := ArithmeticRawReplacementRenamingNodeInputs.kind_next.
Definition binder_result := ArithmeticRawReplacementRenamingNodeInputs.binder_result false.
Definition application_result := ArithmeticRawReplacementRenamingNodeInputs.application_result false.
End ArithmeticRawReplacementNaturalityNodeInputs.
