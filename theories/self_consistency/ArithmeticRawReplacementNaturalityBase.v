(** Compatibility interface: the original adjacent-cutoff declarations are transparent specializations of the shared renaming proof. *)
From PTSrk.SelfConsistency Require Import ArithmeticRawReplacementRenamingBase.
Module ArithmeticRawReplacementNaturalityBase.
Definition get_fact := ArithmeticRawReplacementRenamingBase.get_fact.
Definition map_fact := ArithmeticRawReplacementRenamingBase.map_fact.
Definition environment_lift := ArithmeticRawReplacementRenamingBase.environment_lift false.
Definition cutoff := ArithmeticRawReplacementRenamingBase.cutoff.
Definition variable_get := ArithmeticRawReplacementRenamingBase.variable_get.
Definition variable_lookup := ArithmeticRawReplacementRenamingBase.variable_lookup.
End ArithmeticRawReplacementNaturalityBase.
