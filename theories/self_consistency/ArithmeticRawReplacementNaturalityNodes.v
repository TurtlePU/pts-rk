(** Compatibility interface: the original adjacent-cutoff declarations are transparent specializations of the shared renaming proof. *)
From PTSrk.SelfConsistency Require Import ArithmeticRawReplacementRenamingNodes.
Module ArithmeticRawReplacementNaturalityNodes.
Definition binder_value := ArithmeticRawReplacementRenamingNodes.binder_value false.
Definition application_value := ArithmeticRawReplacementRenamingNodes.application_value false.
End ArithmeticRawReplacementNaturalityNodes.
