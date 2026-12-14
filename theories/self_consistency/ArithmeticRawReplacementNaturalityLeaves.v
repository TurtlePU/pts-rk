(** Compatibility interface: the original adjacent-cutoff declarations are transparent specializations of the shared renaming proof. *)
From PTSrk.SelfConsistency Require Import ArithmeticRawReplacementRenamingLeaves.
Module ArithmeticRawReplacementNaturalityLeaves.
Definition sort_value := ArithmeticRawReplacementRenamingLeaves.sort_value false.
Definition mapped_variable := ArithmeticRawReplacementRenamingLeaves.mapped_variable.
Definition aligned_variable := ArithmeticRawReplacementRenamingLeaves.aligned_variable false.
Definition variable_value := ArithmeticRawReplacementRenamingLeaves.variable_value false.
End ArithmeticRawReplacementNaturalityLeaves.
