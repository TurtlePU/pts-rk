(** Compatibility interface: the original adjacent-cutoff declarations are transparent specializations of the shared renaming proof. *)
From PTSrk.SelfConsistency Require Import ArithmeticRawReplacementRenaming.
Module ArithmeticRawReplacementNaturality.
Definition environment_source_equal := ArithmeticRawReplacementRenaming.environment_source_equal false.
Definition input_source_equal := ArithmeticRawReplacementRenaming.input_source_equal false.
Definition sort_case := ArithmeticRawReplacementRenaming.sort_case false.
Definition variable_case := ArithmeticRawReplacementRenaming.variable_case false.
Definition binder_case := ArithmeticRawReplacementRenaming.binder_case false.
Definition application_case := ArithmeticRawReplacementRenaming.application_case false.
Definition point_step := ArithmeticRawReplacementRenaming.point_step false.
Definition one_step := ArithmeticRawReplacementRenaming.one_step false.
Definition at_step := ArithmeticRawReplacementRenaming.at_step false.
Definition all_natural := ArithmeticRawReplacementRenaming.all_natural false.
Definition replacement_naturality := ArithmeticRawReplacementRenaming.replacement_naturality false.
Definition sentence := ArithmeticRawReplacementRenaming.sentence false.
Definition universal := ArithmeticRawReplacementRenaming.universal false.
End ArithmeticRawReplacementNaturality.
