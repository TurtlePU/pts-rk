(** Shared finite models and numerical covers for typed full binder lifting.
    This interface contains no destination success, environment or totality law. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticModelCarrier ArithmeticNormalizedProgram ArithmeticRelativeModelCarrier ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticTypedEnvironment ArithmeticTypingShiftSetup ArithmeticTypingShiftCarrier ArithmeticTypingShiftOperations ArithmeticTypingShift ArithmeticContextInsertionSyntax ArithmeticHereditaryNaturalitySetup ArithmeticIteratedEnvironmentSyntax ArithmeticLiftedEnvironmentSyntax ArithmeticWorkerConstructionSetup ArithmeticWorkerConstructionSyntax ArithmeticTypedReplacementLift ArithmeticTypedLiftReplacement ArithmeticTypedClassRecovery ArithmeticTypedShiftLambda ArithmeticContextLookupModelSyntax ArithmeticDigitSubstitution.
Module ArithmeticTypedLiftSetup.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Record parameters:=TypedLiftParameters {
 old_source:ArithmeticHereditaryNormalSetup.parameters;
 source_transport:ArithmeticTypingShiftSetup.parameters;
 new_source:ArithmeticHereditaryNormalSetup.parameters;
 worker:ArithmeticWorkerConstructionSetup.parameters;
 target_transport:ArithmeticTypingShiftSetup.parameters;
 new_target:ArithmeticHereditaryNormalSetup.parameters
}.
Definition map_parameters (f:term->term) H:=TypedLiftParameters (ArithmeticHereditaryNormalSetup.map_parameters f (old_source H)) (ArithmeticTypingShiftSetup.map_parameters f (source_transport H)) (ArithmeticHereditaryNormalSetup.map_parameters f (new_source H)) (ArithmeticWorkerConstructionSetup.map_parameters f (worker H)) (ArithmeticTypingShiftSetup.map_parameters f (target_transport H)) (ArithmeticHereditaryNormalSetup.map_parameters f (new_target H)).
Lemma map_parameters_ext H f g (E:forall t,f t=g t) : map_parameters f H=map_parameters g H.
Proof. unfold map_parameters;f_equal;first [apply ArithmeticHereditaryNormalSetup.map_parameters_ext;exact E|apply ArithmeticTypingShiftSetup.map_parameters_ext;exact E|apply ArithmeticWorkerConstructionSetup.map_parameters_ext;exact E]. Qed.
Lemma map_parameters_compose H f g : map_parameters f (map_parameters g H)=map_parameters (fun t=>f (g t)) H.
Proof. destruct H;reflexivity. Qed.
Lemma map_parameters_identity H : map_parameters (fun t=>t) H=H.
Proof. destruct H;unfold map_parameters;cbn [old_source source_transport new_source worker target_transport new_target];rewrite !ArithmeticHereditaryNormalSetup.map_parameters_identity,!ArithmeticTypingShiftSetup.map_parameters_identity,!ArithmeticWorkerConstructionSetup.map_parameters_identity;reflexivity. Qed.
Definition rename_parameters f:=map_parameters (rename_term f).
Definition subst_parameters f:=map_parameters (subst_term f).
Definition up_parameters n:=rename_parameters (fun i=>n+i).
Lemma parameters_inst H t : subst_parameters (replace_zero t) (rename_parameters Datatypes.S H)=H.
Proof. unfold rename_parameters,subst_parameters;rewrite map_parameters_compose;transitivity (map_parameters (fun t=>t) H);
 [apply map_parameters_ext;intro u;apply instantiate_shift_term|apply map_parameters_identity]. Qed.
Lemma parameters_assign n H a : subst_parameters (assign n a) (up_parameters n H)=H.
Proof. unfold up_parameters,rename_parameters,subst_parameters;rewrite map_parameters_compose;transitivity (map_parameters (fun t=>t) H);
 [apply map_parameters_ext;intro u;apply assign_up|apply map_parameters_identity]. Qed.
Lemma parameters_shift H f : rename_parameters (lift_rename f) (rename_parameters Datatypes.S H)=rename_parameters Datatypes.S (rename_parameters f H).
Proof. unfold rename_parameters;rewrite !map_parameters_compose;apply map_parameters_ext;intro t;apply rename_shift. Qed.
Lemma parameters_lift H f : subst_parameters (lift_subst f) (rename_parameters Datatypes.S H)=rename_parameters Datatypes.S (subst_parameters f H).
Proof. unfold rename_parameters,subst_parameters;rewrite !map_parameters_compose;apply map_parameters_ext;intro t;apply ArithmeticDigitSubstitution.lift_shift. Qed.
Definition conditions H:=And (ArithmeticHereditaryNormalSetup.conditions (old_source H)) (And (ArithmeticTypingShiftSetup.conditions (source_transport H)) (And (Le (syntax_bound (old_source H)) (ArithmeticTypingShiftSetup.src_bound (source_transport H))) (And (Le (normal_bound (old_source H)) (ArithmeticTypingShiftSetup.src_bound (source_transport H))) (And (ArithmeticHereditaryNormalSetup.conditions (new_source H)) (And (Le (ArithmeticTypingShiftSetup.out_bound (source_transport H)) (syntax_bound (new_source H))) (And (Le (ArithmeticTypingShiftSetup.out_aux_bound (source_transport H)) (normal_bound (new_source H))) (And (ArithmeticWorkerConstructionSetup.conditions (worker H)) (And (ArithmeticTypingShiftSetup.conditions (target_transport H)) (And (ArithmeticHereditaryNormalSetup.conditions (new_target H)) (And (ArithmeticTypedReplacementLift.cover (worker H) (target_transport H)) (And (Le (ArithmeticTypingShiftSetup.out_bound (target_transport H)) (syntax_bound (new_target H))) (And (Le (ArithmeticTypingShiftSetup.out_aux_bound (target_transport H)) (normal_bound (new_target H))) (And (Le (ArithmeticWorkerConstructionSetup.destination_bound (worker H)) (worker_bound (new_target H))) (And (Le (syntax_bound (ArithmeticWorkerConstructionSetup.source (worker H))) (ArithmeticTypingShiftSetup.src_bound (target_transport H))) (And (Le (normal_bound (ArithmeticWorkerConstructionSetup.source (worker H))) (ArithmeticTypingShiftSetup.src_bound (target_transport H))) (And (Le (ArithmeticHereditaryNaturalitySetup.completion_bound (ArithmeticWorkerConstructionSetup.transport (worker H))) (syntax_bound (new_source H))) (And (Le (ArithmeticTypingShiftSetup.shift_bound (source_transport H)) (ArithmeticWorkerConstructionSyntax.range_bound (worker H))) (And (Le (entry_bound (ArithmeticWorkerConstructionSetup.source (worker H))) (entry_bound (new_target H))) (And (Le (ArithmeticContextLookupModelSyntax.completion_limit (ArithmeticTypingShiftSetup.context_bound (source_transport H))) (syntax_bound (new_source H))) (And (Le (syntax_bound (old_source H)) (ArithmeticTypingShiftSetup.src_bound (target_transport H))) (Eq Zero Zero))))))))))))))))))))).
Lemma conditions_rename H f : rename_formula f (conditions H)=conditions (rename_parameters f H).
Proof. unfold conditions;cbn [rename_formula];rewrite !ArithmeticHereditaryNormalSetup.conditions_rename,
 !ArithmeticTypingShiftSetup.conditions_rename,ArithmeticWorkerConstructionSetup.conditions_rename,
 ArithmeticTypedReplacementLift.cover_rename,ArithmeticContextLookupModelSyntax.completion_limit_rename;reflexivity. Qed.
Definition source_model G H (HM:derives G (conditions H)) : derives G (ArithmeticHereditaryNormalSetup.conditions (old_source H)).
Proof. eapply and_left;exact HM. Defined.
Definition source_transport_model G H (HM:derives G (conditions H)) : derives G (ArithmeticTypingShiftSetup.conditions (source_transport H)).
Proof. eapply and_left;eapply and_right;exact HM. Defined.
Definition source_syntax_cover G H (HM:derives G (conditions H)) : derives G (Le (syntax_bound (old_source H)) (ArithmeticTypingShiftSetup.src_bound (source_transport H))).
Proof. eapply and_left;eapply and_right;eapply and_right;exact HM. Defined.
Definition source_normal_cover G H (HM:derives G (conditions H)) : derives G (Le (normal_bound (old_source H)) (ArithmeticTypingShiftSetup.src_bound (source_transport H))).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;exact HM. Defined.
Definition new_source_model G H (HM:derives G (conditions H)) : derives G (ArithmeticHereditaryNormalSetup.conditions (new_source H)).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact HM. Defined.
Definition source_output_cover G H (HM:derives G (conditions H)) : derives G (Le (ArithmeticTypingShiftSetup.out_bound (source_transport H)) (syntax_bound (new_source H))).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact HM. Defined.
Definition source_output_normal_cover G H (HM:derives G (conditions H)) : derives G (Le (ArithmeticTypingShiftSetup.out_aux_bound (source_transport H)) (normal_bound (new_source H))).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact HM. Defined.
Definition worker_model G H (HM:derives G (conditions H)) : derives G (ArithmeticWorkerConstructionSetup.conditions (worker H)).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact HM. Defined.
Definition target_transport_model G H (HM:derives G (conditions H)) : derives G (ArithmeticTypingShiftSetup.conditions (target_transport H)).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact HM. Defined.
Definition new_target_model G H (HM:derives G (conditions H)) : derives G (ArithmeticHereditaryNormalSetup.conditions (new_target H)).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact HM. Defined.
Definition transport_cover G H (HM:derives G (conditions H)) : derives G (ArithmeticTypedReplacementLift.cover (worker H) (target_transport H)).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact HM. Defined.
Definition target_output_cover G H (HM:derives G (conditions H)) : derives G (Le (ArithmeticTypingShiftSetup.out_bound (target_transport H)) (syntax_bound (new_target H))).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact HM. Defined.
Definition target_output_normal_cover G H (HM:derives G (conditions H)) : derives G (Le (ArithmeticTypingShiftSetup.out_aux_bound (target_transport H)) (normal_bound (new_target H))).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact HM. Defined.
Definition target_worker_cover G H (HM:derives G (conditions H)) : derives G (Le (ArithmeticWorkerConstructionSetup.destination_bound (worker H)) (worker_bound (new_target H))).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact HM. Defined.
Definition target_syntax_cover G H (HM:derives G (conditions H)) : derives G (Le (syntax_bound (ArithmeticWorkerConstructionSetup.source (worker H))) (ArithmeticTypingShiftSetup.src_bound (target_transport H))).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact HM. Defined.
Definition target_normal_cover G H (HM:derives G (conditions H)) : derives G (Le (normal_bound (ArithmeticWorkerConstructionSetup.source (worker H))) (ArithmeticTypingShiftSetup.src_bound (target_transport H))).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact HM. Defined.
Definition source_completion_cover G H (HM:derives G (conditions H)) : derives G (Le (ArithmeticHereditaryNaturalitySetup.completion_bound (ArithmeticWorkerConstructionSetup.transport (worker H))) (syntax_bound (new_source H))).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact HM. Defined.
Definition input_cover G H (HM:derives G (conditions H)) : derives G (Le (ArithmeticTypingShiftSetup.shift_bound (source_transport H)) (ArithmeticWorkerConstructionSyntax.range_bound (worker H))).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact HM. Defined.
Definition entry_cover G H (HM:derives G (conditions H)) : derives G (Le (entry_bound (ArithmeticWorkerConstructionSetup.source (worker H))) (entry_bound (new_target H))).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact HM. Defined.
Definition coverage_cover G H (HM:derives G (conditions H)) : derives G (Le (ArithmeticContextLookupModelSyntax.completion_limit (ArithmeticTypingShiftSetup.context_bound (source_transport H))) (syntax_bound (new_source H))).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact HM. Defined.
Definition numeric_cover G H (HM:derives G (conditions H)) : derives G (Le (syntax_bound (old_source H)) (ArithmeticTypingShiftSetup.src_bound (target_transport H))).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact HM. Defined.
Definition old_target H:=ArithmeticWorkerConstructionSetup.source (worker H).
End ArithmeticTypedLiftSetup.
Print Assumptions ArithmeticTypedLiftSetup.conditions_rename.
Print Assumptions ArithmeticTypedLiftSetup.coverage_cover.
