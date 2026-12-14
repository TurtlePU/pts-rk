(** Boundedness and substitution of the literal finite-model conditions. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticCallSyntax ArithmeticCheckerFacts ArithmeticHornModelSubstitution ArithmeticLeastModelSubstitution ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticPositiveClosureSyntax ArithmeticPositiveSyntax ArithmeticHereditaryFacts ArithmeticHereditaryProgram ArithmeticOffsetShiftProgram ArithmeticOffsetShiftCoherenceSetup ArithmeticOffsetShiftEnvelopes ArithmeticOffsetScopeOperations ArithmeticInterchangeCarrier ArithmeticOffsetEnvironmentProgram ArithmeticOffsetEnvironmentBounds ArithmeticOffsetEnvironmentSetup ArithmeticOffsetEnvironmentCoherenceSyntax ArithmeticEnvironmentAppendSetup ArithmeticEnvironmentAppendShiftSyntax ArithmeticVariableEnvironmentProgram ArithmeticVariableListBounds ArithmeticIteratedEnvironmentSetup ArithmeticIteratedEnvironmentBounds.
Module ArithmeticIteratedEnvironmentModelActions.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticHornModelSubstitution.ArithmeticHornModelSubstitution ArithmeticLeastModelSubstitution.ArithmeticLeastModelSubstitution ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticPositiveClosureSyntax.ArithmeticPositiveClosureSyntax ArithmeticPositiveSyntax.ArithmeticPositiveSyntax ArithmeticIteratedEnvironmentSetup.ArithmeticIteratedEnvironmentSetup.
Lemma hereditary_subst V R m T n f : subst_formula f (ArithmeticHereditaryFacts.model V R m T n)=
 ArithmeticHereditaryFacts.model (subst_term f V) (subst_term f R) (subst_term f m) (subst_term f T) (subst_term f n).
Proof. unfold ArithmeticHereditaryFacts.model;rewrite least_subst,relative_operator_subst;reflexivity. Qed.
Lemma hereditary_bounded V R m T n : bounded (ArithmeticHereditaryFacts.model V R m T n).
Proof. apply least_bounded,operator_bounded. Qed.
Lemma conditions_subst P f : subst_formula f (conditions P)=conditions (subst_parameters f P).
Proof.
 unfold conditions,ArithmeticOffsetEnvironmentSetup.conditions,ArithmeticOffsetShiftCoherenceSetup.conditions,
 ArithmeticOffsetEnvironmentCoherenceSyntax.cover,ArithmeticEnvironmentAppendShiftSyntax.cover,identity_limit,
 ArithmeticOffsetScopeOperations.limit,ArithmeticHereditaryProgram.query.
 cbn [subst_formula];rewrite !original_model_subst,!ArithmeticOffsetShiftProgram.model_subst,!hereditary_subst,
 !ArithmeticOffsetEnvironmentProgram.model_subst,!ArithmeticVariableEnvironmentProgram.model_subst,
 !ArithmeticIteratedEnvironmentBounds.interchange_limit_subst,!ArithmeticOffsetShiftEnvelopes.limit_subst,
 !ArithmeticOffsetEnvironmentBounds.limit_subst,!ArithmeticEnvironmentAppendSetup.limit_subst,
 !ArithmeticVariableListBounds.limit_subst,!invoke_subst;reflexivity.
Qed.
Lemma conditions_bounded P : bounded (conditions P).
Proof.
 unfold conditions,ArithmeticOffsetEnvironmentSetup.conditions,ArithmeticOffsetShiftCoherenceSetup.conditions,
 ArithmeticOffsetEnvironmentCoherenceSyntax.cover,ArithmeticEnvironmentAppendShiftSyntax.cover.
 apply bounded_and.
 - apply bounded_and.
   + apply bounded_and;[apply original_model_bounded|].
     apply bounded_and;[apply ArithmeticOffsetShiftProgram.model_bounded|].
     apply bounded_and;[apply original_model_bounded|constructor].
   + apply bounded_and;[apply original_model_bounded|].
     apply bounded_and;[apply hereditary_bounded|].
     apply bounded_and;[apply ArithmeticOffsetEnvironmentProgram.model_bounded|].
     apply bounded_and;[apply hereditary_bounded|].
     repeat apply bounded_and;constructor.
 - apply bounded_and;[constructor|].
   apply bounded_and;[apply hereditary_bounded|].
   apply bounded_and;[apply ArithmeticOffsetEnvironmentProgram.model_bounded|].
   apply bounded_and;[constructor|].
   apply bounded_and;[constructor|].
   apply bounded_and;[constructor|].
   apply bounded_and;[constructor|].
   apply bounded_and;[apply ArithmeticVariableEnvironmentProgram.model_bounded|constructor].
Qed.
End ArithmeticIteratedEnvironmentModelActions.
Print Assumptions ArithmeticIteratedEnvironmentModelActions.conditions_subst.
Print Assumptions ArithmeticIteratedEnvironmentModelActions.conditions_bounded.
