(** Boundedness and substitution for the complete literal worker setup. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ArithmeticFormulaActions ArithmeticCallSyntax ArithmeticHornModelSubstitution ArithmeticLeastModelSubstitution ArithmeticRelativeHornSyntax ArithmeticNormalizedFacts ArithmeticEnvironmentInvariantProgram ArithmeticEnvironmentMapProgram ArithmeticEnvironmentMapSetup ArithmeticEnvironmentAlignmentSetup ArithmeticHereditaryNormalSetup ArithmeticHereditaryNaturalitySetup ArithmeticNormalEnvironmentBounds ArithmeticNormalEnvironmentShiftSyntax ArithmeticNormalCallBounds ArithmeticMappedLookupConstruction ArithmeticIdentityAlignmentSyntax ArithmeticEnvironmentLookupShiftConstruction ArithmeticIteratedEnvironmentModelActions ArithmeticIteratedEnvironmentSetup ArithmeticIteratedEnvironmentBounds ArithmeticVariableEnvironmentProgram ArithmeticVariableListBounds ArithmeticSingleEnvironmentBounds ArithmeticShiftEnvelopes ArithmeticCheckerProgram ArithmeticHereditaryProgram ArithmeticWorkerSourceScope ArithmeticWorkerTransportOutput ArithmeticWorkerTransportSyntax ArithmeticWorkerTransportResults ArithmeticWorkerConstructionSetup.
Module ArithmeticWorkerConstructionModelActions.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticHornModelSubstitution.ArithmeticHornModelSubstitution ArithmeticLeastModelSubstitution.ArithmeticLeastModelSubstitution ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticWorkerConstructionSetup.ArithmeticWorkerConstructionSetup.
Lemma normalized_subst V R m T n f : subst_formula f (ArithmeticNormalizedFacts.model V R m T n)=ArithmeticNormalizedFacts.model (subst_term f V) (subst_term f R) (subst_term f m) (subst_term f T) (subst_term f n).
Proof. unfold ArithmeticNormalizedFacts.model;rewrite least_subst,relative_operator_subst;reflexivity. Qed.
Lemma normalized_bounded V R m T n : bounded (ArithmeticNormalizedFacts.model V R m T n).
Proof. apply least_bounded,operator_bounded. Qed.
Lemma conditions_bounded P : bounded (conditions P).
Proof.
 unfold conditions.
 apply bounded_and.
 - unfold ArithmeticHereditaryNormalSetup.conditions.
   apply bounded_and;[apply original_model_bounded|].
   apply bounded_and;[apply normalized_bounded|].
   apply bounded_and;[apply ArithmeticIteratedEnvironmentModelActions.hereditary_bounded|].
   apply bounded_and;[apply ArithmeticEnvironmentInvariantProgram.model_bounded|].
   unfold ArithmeticNormalEnvironmentBounds.cover,ArithmeticNormalEnvironmentShiftSyntax.bounds;
   repeat apply bounded_and;constructor.
 - apply bounded_and.
   + unfold ArithmeticHereditaryNaturalitySetup.conditions,ArithmeticEnvironmentAlignmentSetup.conditions.
     apply bounded_and.
     * apply bounded_and.
       -- unfold ArithmeticEnvironmentMapSetup.conditions.
          apply bounded_and;[apply original_model_bounded|].
          apply bounded_and;[apply ArithmeticIteratedEnvironmentModelActions.hereditary_bounded|].
          apply bounded_and;[apply original_model_bounded|].
          apply bounded_and;[apply ArithmeticEnvironmentMapProgram.model_bounded|].
          repeat apply bounded_and;constructor.
       -- constructor.
     * apply bounded_and;[constructor|].
       apply bounded_and;[apply ArithmeticIteratedEnvironmentModelActions.hereditary_bounded|constructor].
   + apply bounded_and;[apply ArithmeticIteratedEnvironmentModelActions.conditions_bounded|].
     apply bounded_and;[apply original_model_bounded|].
     apply bounded_and;[apply ArithmeticIteratedEnvironmentModelActions.hereditary_bounded|].
     apply bounded_and;[apply ArithmeticVariableEnvironmentProgram.model_bounded|].
     apply bounded_and;[apply ArithmeticIteratedEnvironmentModelActions.hereditary_bounded|].
     repeat apply bounded_and;constructor.
Qed.
Lemma conditions_subst P f : subst_formula f (conditions P)=conditions (subst_parameters f P).
Proof.
 unfold conditions,ArithmeticHereditaryNormalSetup.conditions,ArithmeticHereditaryNaturalitySetup.conditions,
 ArithmeticEnvironmentAlignmentSetup.conditions,ArithmeticEnvironmentMapSetup.conditions,
 ArithmeticNormalEnvironmentBounds.cover,ArithmeticNormalEnvironmentShiftSyntax.bounds,
 ArithmeticWorkerTransportSyntax.target_model,ArithmeticMappedLookupConstruction.output_model,
 ArithmeticIdentityAlignmentSyntax.zero_guard.
 cbn [subst_formula].
 rewrite !original_model_subst,!normalized_subst,!ArithmeticIteratedEnvironmentModelActions.hereditary_subst,
 !ArithmeticEnvironmentInvariantProgram.model_subst,!ArithmeticEnvironmentMapProgram.model_subst,
 !ArithmeticVariableEnvironmentProgram.model_subst,!ArithmeticIteratedEnvironmentModelActions.conditions_subst.
 unfold ArithmeticNormalCallBounds.both_head,ArithmeticEnvironmentMapSetup.map_limit,
 ArithmeticEnvironmentAlignmentSetup.limit,ArithmeticMappedLookupConstruction.limit,
 ArithmeticEnvironmentLookupShiftConstruction.limit,ArithmeticWorkerSourceScope.head_limit,
 ArithmeticWorkerTransportOutput.shift_limit,ArithmeticWorkerTransportOutput.output_limit,
 ArithmeticWorkerTransportOutput.composite_query,ArithmeticWorkerTransportOutput.composite_limit,
 ArithmeticWorkerTransportSyntax.replacement_limit,ArithmeticWorkerTransportResults.application_limit,
 ArithmeticWorkerTransportResults.substitution_limit,ArithmeticHereditaryProgram.query.
 rewrite !invoke_subst;cbn [map];rewrite !ArithmeticShiftEnvelopes.limit_subst,
 ?ArithmeticShiftEnvelopes.exponent_subst,!ArithmeticVariableListBounds.limit_subst,
 !ArithmeticSingleEnvironmentBounds.limit_subst,!ArithmeticIteratedEnvironmentBounds.interchange_limit_subst.
 reflexivity.
Qed.
End ArithmeticWorkerConstructionModelActions.
Print Assumptions ArithmeticWorkerConstructionModelActions.conditions_bounded.
Print Assumptions ArithmeticWorkerConstructionModelActions.conditions_subst.
