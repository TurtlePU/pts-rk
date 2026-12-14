(** Compatibility interface: the original adjacent-cutoff declarations are transparent specializations of the shared renaming proof. *)
From PTSrk.SelfConsistency Require Import ArithmeticRawReplacementRenamingSyntax.
Module ArithmeticRawReplacementNaturalitySyntax.
Definition model := ArithmeticRawReplacementRenamingSyntax.model.
Definition raw := ArithmeticRawReplacementRenamingSyntax.raw.
Definition replaced := ArithmeticRawReplacementRenamingSyntax.replaced.
Definition model_rename := ArithmeticRawReplacementRenamingSyntax.model_rename.
Definition model_subst := ArithmeticRawReplacementRenamingSyntax.model_subst.
Definition raw_rename := ArithmeticRawReplacementRenamingSyntax.raw_rename.
Definition raw_subst := ArithmeticRawReplacementRenamingSyntax.raw_subst.
Definition raw_bounded := ArithmeticRawReplacementRenamingSyntax.raw_bounded.
Definition replaced_rename := ArithmeticRawReplacementRenamingSyntax.replaced_rename.
Definition replaced_subst := ArithmeticRawReplacementRenamingSyntax.replaced_subst.
Definition replaced_bounded := ArithmeticRawReplacementRenamingSyntax.replaced_bounded.
Definition raw_field := ArithmeticRawReplacementRenamingSyntax.raw_field.
Definition environment_bounded := ArithmeticRawReplacementRenamingSyntax.environment_bounded false.
Definition input_bounded := ArithmeticRawReplacementRenamingSyntax.input_bounded false.
Definition point := ArithmeticRawReplacementRenamingSyntax.point false.
Definition one_at := ArithmeticRawReplacementRenamingSyntax.one_at false.
Definition at_code := ArithmeticRawReplacementRenamingSyntax.at_code false.
Definition property := ArithmeticRawReplacementRenamingSyntax.property false.
Definition point_bounded := ArithmeticRawReplacementRenamingSyntax.point_bounded false.
Definition point_rename := ArithmeticRawReplacementRenamingSyntax.point_rename false.
Definition point_subst := ArithmeticRawReplacementRenamingSyntax.point_subst false.
Definition one_bounded := ArithmeticRawReplacementRenamingSyntax.one_bounded false.
Definition one_rename := ArithmeticRawReplacementRenamingSyntax.one_rename false.
Definition one_subst := ArithmeticRawReplacementRenamingSyntax.one_subst false.
Definition at_bounded := ArithmeticRawReplacementRenamingSyntax.at_bounded false.
Definition at_rename := ArithmeticRawReplacementRenamingSyntax.at_rename false.
Definition at_subst := ArithmeticRawReplacementRenamingSyntax.at_subst false.
Definition property_inst := ArithmeticRawReplacementRenamingSyntax.property_inst false.
Definition property_rename := ArithmeticRawReplacementRenamingSyntax.property_rename false.
Definition past_property := ArithmeticRawReplacementRenamingSyntax.past_property false.
Definition one_use := ArithmeticRawReplacementRenamingSyntax.one_use false.
Definition use_at := ArithmeticRawReplacementRenamingSyntax.use_at false.
Definition prior_value := ArithmeticRawReplacementRenamingSyntax.prior_value false.
End ArithmeticRawReplacementNaturalitySyntax.
