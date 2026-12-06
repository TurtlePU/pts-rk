(** Fixed supporting models for counted Standard substitution. The head-substitution and replacement-offset models are independent and are enlarged into one common pair of counted models. Every linking obligation is an explicit model certificate or numerical capacity; no substitution or normalization theorem is a premise. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticHeadSubstitutionSetup ArithmeticHeadSubstitutionBounds ArithmeticStandardOffsetSetup ArithmeticHeadPathProgram ArithmeticStandardProgram ArithmeticTermNodesProgram ArithmeticTermNodesBounds ArithmeticStandardSubstitutionBudget ArithmeticWeakSubstitutionSetup ArithmeticWeakOffsetSetup ArithmeticReadbackScopeBounds ArithmeticStandardBounds ArithmeticNormalizedFacts ArithmeticNeutralTraceSetup.
Module ArithmeticCountedSubstitutionSetup.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors .
Record parameters:=CountedSubstitutionParameters {
 head_setup:ArithmeticHeadSubstitutionSetup.parameters;
 offset_setup:ArithmeticStandardOffsetSetup.parameters;
 old_path_bound:term;
 old_path_table:term;
 old_standard_bound:term;
 old_standard_table:term;
 nodes_bound:term;
 nodes_table:term;
 substitution_path_bound:term;
 substitution_path_table:term;
 common_bound:term;
 common_table:term;
 normal_bound:term;
 normal_table:term;
 path_bound:term;
 path_table:term;
 standard_bound:term;
 standard_table:term
}.
Definition map_parameters (f:term->term) P:=CountedSubstitutionParameters (ArithmeticHeadSubstitutionSetup.map_parameters f (head_setup P)) (ArithmeticStandardOffsetSetup.map_parameters f (offset_setup P)) (f (old_path_bound P)) (f (old_path_table P)) (f (old_standard_bound P)) (f (old_standard_table P)) (f (nodes_bound P)) (f (nodes_table P)) (f (substitution_path_bound P)) (f (substitution_path_table P)) (f (common_bound P)) (f (common_table P)) (f (normal_bound P)) (f (normal_table P)) (f (path_bound P)) (f (path_table P)) (f (standard_bound P)) (f (standard_table P)).
Lemma map_parameters_ext P f g (E:forall t,f t=g t) : map_parameters f P=map_parameters g P.
Proof. destruct P;unfold map_parameters;cbn [head_setup offset_setup old_path_bound old_path_table old_standard_bound old_standard_table nodes_bound nodes_table substitution_path_bound substitution_path_table common_bound common_table normal_bound normal_table path_bound path_table standard_bound standard_table];rewrite (ArithmeticHeadSubstitutionSetup.map_parameters_ext _ f g E),(ArithmeticStandardOffsetSetup.map_parameters_ext _ f g E);repeat rewrite E;reflexivity. Qed.
Lemma map_parameters_compose P f g : map_parameters f (map_parameters g P)=map_parameters (fun t=>f (g t)) P.
Proof. destruct P;unfold map_parameters;cbn [head_setup offset_setup old_path_bound old_path_table old_standard_bound old_standard_table nodes_bound nodes_table substitution_path_bound substitution_path_table common_bound common_table normal_bound normal_table path_bound path_table standard_bound standard_table];rewrite ArithmeticHeadSubstitutionSetup.map_parameters_compose,ArithmeticStandardOffsetSetup.map_parameters_compose;reflexivity. Qed.
Lemma map_parameters_identity P : map_parameters (fun t=>t) P=P.
Proof. destruct P;unfold map_parameters;cbn [head_setup offset_setup old_path_bound old_path_table old_standard_bound old_standard_table nodes_bound nodes_table substitution_path_bound substitution_path_table common_bound common_table normal_bound normal_table path_bound path_table standard_bound standard_table];rewrite ArithmeticHeadSubstitutionSetup.map_parameters_identity,ArithmeticStandardOffsetSetup.map_parameters_identity;reflexivity. Qed.
Definition rename_parameters f:=map_parameters (rename_term f).
Definition subst_parameters f:=map_parameters (subst_term f).
Definition up_parameters n:=rename_parameters (fun i=>n+i).
Lemma up_parameters_rename n P f : rename_parameters (lift_many n f) (up_parameters n P)=up_parameters n (rename_parameters f P).
Proof. unfold up_parameters,rename_parameters;rewrite !map_parameters_compose;apply map_parameters_ext;intro t;apply up_rename. Qed.
Lemma up_parameters_subst n P f : subst_parameters (lifts n f) (up_parameters n P)=up_parameters n (subst_parameters f P).
Proof. unfold up_parameters,rename_parameters,subst_parameters;rewrite !map_parameters_compose;apply map_parameters_ext;intro t;apply lifted_up. Qed.
Lemma parameters_inst P t : subst_parameters (replace_zero t) (rename_parameters Datatypes.S P)=P.
Proof. unfold rename_parameters,subst_parameters;rewrite map_parameters_compose;transitivity (map_parameters (fun x=>x) P);[apply map_parameters_ext;intro x;apply instantiate_shift_term|apply map_parameters_identity]. Qed.
Lemma parameters_assign n P a : subst_parameters (assign n a) (up_parameters n P)=P.
Proof. unfold up_parameters,rename_parameters,subst_parameters;rewrite map_parameters_compose;transitivity (map_parameters (fun x=>x) P);[apply map_parameters_ext;intro x;apply assign_up|apply map_parameters_identity]. Qed.
Lemma parameters_shift P f : rename_parameters (lift_rename f) (rename_parameters Datatypes.S P)=
  rename_parameters Datatypes.S (rename_parameters f P).
Proof. unfold rename_parameters;rewrite !map_parameters_compose;apply map_parameters_ext;intro t;apply rename_shift. Qed.
Lemma head_setup_rename P f : ArithmeticHeadSubstitutionSetup.rename_parameters f (head_setup P)=head_setup (rename_parameters f P).
Proof. reflexivity. Qed.
Lemma head_setup_subst P f : ArithmeticHeadSubstitutionSetup.subst_parameters f (head_setup P)=head_setup (subst_parameters f P).
Proof. reflexivity. Qed.
Lemma offset_setup_rename P f : ArithmeticStandardOffsetSetup.rename_parameters f (offset_setup P)=offset_setup (rename_parameters f P).
Proof. reflexivity. Qed.
Lemma offset_setup_subst P f : ArithmeticStandardOffsetSetup.subst_parameters f (offset_setup P)=offset_setup (subst_parameters f P).
Proof. reflexivity. Qed.
Definition src_bound P:=ArithmeticHeadSubstitutionSetup.source_bound (head_setup P).
Definition src_table P:=ArithmeticHeadSubstitutionSetup.source_table (head_setup P).
Definition src_aux P:=ArithmeticHeadSubstitutionSetup.source_aux (head_setup P).
Definition sub_bound P:=ArithmeticHeadSubstitutionSetup.sub_bound (head_setup P).
Definition sub_table P:=ArithmeticHeadSubstitutionSetup.sub_table (head_setup P).
Definition raw_source_bound P:=ArithmeticHeadSubstitutionSetup.raw_source_bound (head_setup P).
Definition raw_source_table P:=ArithmeticHeadSubstitutionSetup.raw_source_table (head_setup P).
Definition raw_scope_bound P:=ArithmeticHeadSubstitutionSetup.raw_scope_bound (head_setup P).
Definition raw_scope_table P:=ArithmeticHeadSubstitutionSetup.raw_scope_table (head_setup P).
Definition raw_offset_bound P:=ArithmeticHeadSubstitutionSetup.raw_offset_bound (head_setup P).
Definition raw_offset_syntax P:=ArithmeticHeadSubstitutionSetup.raw_offset_syntax (head_setup P).
Definition raw_offset_table P:=ArithmeticHeadSubstitutionSetup.raw_offset_table (head_setup P).
Definition head_aux_bound P:=ArithmeticHeadSubstitutionSetup.out_aux_bound (head_setup P).
Definition head_aux P:=ArithmeticHeadSubstitutionSetup.out_aux (head_setup P).
Definition head_original_bound P:=ArithmeticWeakSubstitutionSetup.out_bound (ArithmeticHeadSubstitutionSetup.weak_setup (head_setup P)).
Definition head_original_table P:=ArithmeticWeakSubstitutionSetup.out_original (ArithmeticHeadSubstitutionSetup.weak_setup (head_setup P)).
Definition offset_original_bound P:=ArithmeticWeakOffsetSetup.out_bound (ArithmeticStandardOffsetSetup.weak_setup (offset_setup P)).
Definition offset_original_table P:=ArithmeticWeakOffsetSetup.out_original (ArithmeticStandardOffsetSetup.weak_setup (offset_setup P)).
Definition replacement_bound P:=ArithmeticStandardOffsetSetup.old_standard_bound (offset_setup P).
Definition field_limit P:=Add (sub_bound P) (Add (replacement_bound P) (ArithmeticStandardSubstitutionBudget.charge (old_standard_bound P) (nodes_bound P) (replacement_bound P))).
Lemma field_limit_rename P f : rename_term f (field_limit P)=field_limit (rename_parameters f P).
Proof. reflexivity. Qed.
Lemma field_limit_subst P f : subst_term f (field_limit P)=field_limit (subst_parameters f P).
Proof. reflexivity. Qed.
Definition head_conditions_f P:=ArithmeticHeadSubstitutionSetup.conditions (head_setup P).
Lemma head_conditions_rename P f : rename_formula f (head_conditions_f P)=head_conditions_f (rename_parameters f P).
Proof. unfold head_conditions_f;cbn [rename_formula];rewrite ArithmeticHeadSubstitutionSetup.conditions_rename,head_setup_rename;reflexivity. Qed.
Definition offset_conditions_f P:=ArithmeticStandardOffsetSetup.conditions (offset_setup P).
Lemma offset_conditions_rename P f : rename_formula f (offset_conditions_f P)=offset_conditions_f (rename_parameters f P).
Proof. unfold offset_conditions_f;cbn [rename_formula];rewrite ArithmeticStandardOffsetSetup.conditions_rename,offset_setup_rename;reflexivity. Qed.
Definition source_path_f P:=ArithmeticHeadPathProgram.model (old_path_bound P) (src_aux P) (Succ (src_bound P)) (old_path_table P).
Lemma source_path_rename P f : rename_formula f (source_path_f P)=source_path_f (rename_parameters f P).
Proof. unfold source_path_f;cbn [rename_formula];rewrite ArithmeticHeadPathProgram.model_rename;reflexivity. Qed.
Definition source_standard_f P:=ArithmeticStandardProgram.model (old_standard_bound P) (old_path_table P) (Succ (old_path_bound P)) (old_standard_table P).
Lemma source_standard_rename P f : rename_formula f (source_standard_f P)=source_standard_f (rename_parameters f P).
Proof. unfold source_standard_f;cbn [rename_formula];rewrite ArithmeticStandardProgram.model_rename;reflexivity. Qed.
Definition node_model_f P:=ArithmeticTermNodesProgram.model (nodes_bound P) (nodes_table P).
Lemma node_model_rename P f : rename_formula f (node_model_f P)=node_model_f (rename_parameters f P).
Proof. unfold node_model_f;cbn [rename_formula];rewrite ArithmeticTermNodesProgram.model_rename;reflexivity. Qed.
Definition substitution_path_f P:=ArithmeticHeadPathProgram.model (substitution_path_bound P) (head_aux P) (Succ (head_aux_bound P)) (substitution_path_table P).
Lemma substitution_path_rename P f : rename_formula f (substitution_path_f P)=substitution_path_f (rename_parameters f P).
Proof. unfold substitution_path_f;cbn [rename_formula];rewrite ArithmeticHeadPathProgram.model_rename;reflexivity. Qed.
Definition common_original_f P:=model (common_bound P) (common_table P) (Succ (common_bound P)).
Lemma common_original_rename P f : rename_formula f (common_original_f P)=common_original_f (rename_parameters f P).
Proof. unfold common_original_f;cbn [rename_formula];rewrite model_rename;reflexivity. Qed.
Definition common_normal_f P:=ArithmeticNormalizedFacts.model (normal_bound P) (common_table P) (Succ (common_bound P)) (normal_table P) (Succ (normal_bound P)).
Lemma common_normal_rename P f : rename_formula f (common_normal_f P)=common_normal_f (rename_parameters f P).
Proof. unfold common_normal_f;cbn [rename_formula];rewrite ArithmeticNormalizedFacts.model_rename;reflexivity. Qed.
Definition target_path_f P:=ArithmeticHeadPathProgram.model (path_bound P) (normal_table P) (Succ (normal_bound P)) (path_table P).
Lemma target_path_rename P f : rename_formula f (target_path_f P)=target_path_f (rename_parameters f P).
Proof. unfold target_path_f;cbn [rename_formula];rewrite ArithmeticHeadPathProgram.model_rename;reflexivity. Qed.
Definition target_standard_f P:=ArithmeticStandardProgram.model (standard_bound P) (path_table P) (Succ (path_bound P)) (standard_table P).
Lemma target_standard_rename P f : rename_formula f (target_standard_f P)=target_standard_f (rename_parameters f P).
Proof. unfold target_standard_f;cbn [rename_formula];rewrite ArithmeticStandardProgram.model_rename;reflexivity. Qed.
Definition head_capacity_f P:=Le (ArithmeticHeadSubstitutionBounds.limit (head_setup P) (old_path_bound P)) (substitution_path_bound P).
Lemma head_capacity_rename P f : rename_formula f (head_capacity_f P)=head_capacity_f (rename_parameters f P).
Proof. unfold head_capacity_f;cbn [rename_formula];rewrite ArithmeticHeadSubstitutionBounds.limit_rename,head_setup_rename;reflexivity. Qed.
Definition weak_scope_capacity_f P:=Le (ArithmeticReadbackScopeBounds.limit (src_bound P) (src_bound P)) (raw_source_bound P).
Lemma weak_scope_capacity_rename P f : rename_formula f (weak_scope_capacity_f P)=weak_scope_capacity_f (rename_parameters f P).
Proof. unfold weak_scope_capacity_f;cbn [rename_formula];rewrite ArithmeticReadbackScopeBounds.limit_rename;reflexivity. Qed.
Definition path_scope_capacity_f P:=Le (ArithmeticReadbackScopeBounds.limit Zero (old_path_bound P)) (raw_source_bound P).
Lemma path_scope_capacity_rename P f : rename_formula f (path_scope_capacity_f P)=path_scope_capacity_f (rename_parameters f P).
Proof. unfold path_scope_capacity_f;cbn [rename_formula];rewrite ArithmeticReadbackScopeBounds.limit_rename;reflexivity. Qed.
Definition source_scope_capacity_f P:=Le (old_standard_bound P) (raw_source_bound P).
Lemma source_scope_capacity_rename P f : rename_formula f (source_scope_capacity_f P)=source_scope_capacity_f (rename_parameters f P).
Proof. unfold source_scope_capacity_f;cbn [rename_formula];reflexivity. Qed.
Definition offset_capacity_f P:=Le (raw_offset_bound P) (ArithmeticStandardOffsetSetup.offset_bound (offset_setup P)).
Lemma offset_capacity_rename P f : rename_formula f (offset_capacity_f P)=offset_capacity_f (rename_parameters f P).
Proof. unfold offset_capacity_f;cbn [rename_formula];reflexivity. Qed.
Definition offset_scope_capacity_f P:=Le (raw_source_bound P) (ArithmeticStandardOffsetSetup.scope_bound (offset_setup P)).
Lemma offset_scope_capacity_rename P f : rename_formula f (offset_scope_capacity_f P)=offset_scope_capacity_f (rename_parameters f P).
Proof. unfold offset_scope_capacity_f;cbn [rename_formula];reflexivity. Qed.
Definition offset_depth_capacity_f P:=Le (old_standard_bound P) (ArithmeticStandardOffsetSetup.src_bound (offset_setup P)).
Lemma offset_depth_capacity_rename P f : rename_formula f (offset_depth_capacity_f P)=offset_depth_capacity_f (rename_parameters f P).
Proof. unfold offset_depth_capacity_f;cbn [rename_formula];reflexivity. Qed.
Definition head_original_capacity_f P:=Le (head_original_bound P) (common_bound P).
Lemma head_original_capacity_rename P f : rename_formula f (head_original_capacity_f P)=head_original_capacity_f (rename_parameters f P).
Proof. unfold head_original_capacity_f;cbn [rename_formula];reflexivity. Qed.
Definition offset_original_capacity_f P:=Le (offset_original_bound P) (common_bound P).
Lemma offset_original_capacity_rename P f : rename_formula f (offset_original_capacity_f P)=offset_original_capacity_f (rename_parameters f P).
Proof. unfold offset_original_capacity_f;cbn [rename_formula];reflexivity. Qed.
Definition head_auxiliary_capacity_f P:=Le (head_aux_bound P) (normal_bound P).
Lemma head_auxiliary_capacity_rename P f : rename_formula f (head_auxiliary_capacity_f P)=head_auxiliary_capacity_f (rename_parameters f P).
Proof. unfold head_auxiliary_capacity_f;cbn [rename_formula];reflexivity. Qed.
Definition offset_auxiliary_capacity_f P:=Le (ArithmeticStandardOffsetSetup.out_aux_bound (offset_setup P)) (normal_bound P).
Lemma offset_auxiliary_capacity_rename P f : rename_formula f (offset_auxiliary_capacity_f P)=offset_auxiliary_capacity_f (rename_parameters f P).
Proof. unfold offset_auxiliary_capacity_f;cbn [rename_formula];reflexivity. Qed.
Definition head_path_capacity_f P:=Le (substitution_path_bound P) (path_bound P).
Lemma head_path_capacity_rename P f : rename_formula f (head_path_capacity_f P)=head_path_capacity_f (rename_parameters f P).
Proof. unfold head_path_capacity_f;cbn [rename_formula];reflexivity. Qed.
Definition offset_path_capacity_f P:=Le (ArithmeticStandardOffsetSetup.new_path_bound (offset_setup P)) (path_bound P).
Lemma offset_path_capacity_rename P f : rename_formula f (offset_path_capacity_f P)=offset_path_capacity_f (rename_parameters f P).
Proof. unfold offset_path_capacity_f;cbn [rename_formula];reflexivity. Qed.
Definition offset_standard_capacity_f P:=Le (ArithmeticStandardOffsetSetup.new_standard_bound (offset_setup P)) (standard_bound P).
Lemma offset_standard_capacity_rename P f : rename_formula f (offset_standard_capacity_f P)=offset_standard_capacity_f (rename_parameters f P).
Proof. unfold offset_standard_capacity_f;cbn [rename_formula];reflexivity. Qed.
Definition path_capacity_f P:=Le (ArithmeticStandardBounds.limit (normal_bound P)) (path_bound P).
Lemma path_capacity_rename P f : rename_formula f (path_capacity_f P)=path_capacity_f (rename_parameters f P).
Proof. unfold path_capacity_f;cbn [rename_formula];rewrite ArithmeticStandardBounds.limit_rename;reflexivity. Qed.
Definition standard_capacity_f P:=Le (ArithmeticStandardBounds.limit (normal_bound P)) (standard_bound P).
Lemma standard_capacity_rename P f : rename_formula f (standard_capacity_f P)=standard_capacity_f (rename_parameters f P).
Proof. unfold standard_capacity_f;cbn [rename_formula];rewrite ArithmeticStandardBounds.limit_rename;reflexivity. Qed.
Definition field_capacity_f P:=Le (field_limit P) (normal_bound P).
Lemma field_capacity_rename P f : rename_formula f (field_capacity_f P)=field_capacity_f (rename_parameters f P).
Proof. unfold field_capacity_f;cbn [rename_formula];rewrite field_limit_rename;reflexivity. Qed.
Definition node_capacity_f P:=Le (ArithmeticTermNodesBounds.limit (raw_source_bound P)) (nodes_bound P).
Lemma node_capacity_rename P f : rename_formula f (node_capacity_f P)=node_capacity_f (rename_parameters f P).
Proof. unfold node_capacity_f;cbn [rename_formula];rewrite ArithmeticTermNodesBounds.limit_rename;reflexivity. Qed.
Definition conditions P:=And (head_conditions_f P) (And (offset_conditions_f P) (And (source_path_f P) (And (source_standard_f P) (And (node_model_f P) (And (substitution_path_f P) (And (common_original_f P) (And (common_normal_f P) (And (target_path_f P) (And (target_standard_f P) (And (head_capacity_f P) (And (weak_scope_capacity_f P) (And (path_scope_capacity_f P) (And (source_scope_capacity_f P) (And (offset_capacity_f P) (And (offset_scope_capacity_f P) (And (offset_depth_capacity_f P) (And (head_original_capacity_f P) (And (offset_original_capacity_f P) (And (head_auxiliary_capacity_f P) (And (offset_auxiliary_capacity_f P) (And (head_path_capacity_f P) (And (offset_path_capacity_f P) (And (offset_standard_capacity_f P) (And (path_capacity_f P) (And (standard_capacity_f P) (And (field_capacity_f P) (And (node_capacity_f P) (Eq Zero Zero)))))))))))))))))))))))))))).
Lemma conditions_rename P f : rename_formula f (conditions P)=conditions (rename_parameters f P).
Proof. unfold conditions;cbn [rename_formula];rewrite head_conditions_rename,offset_conditions_rename,source_path_rename,source_standard_rename,node_model_rename,substitution_path_rename,common_original_rename,common_normal_rename,target_path_rename,target_standard_rename,head_capacity_rename,weak_scope_capacity_rename,path_scope_capacity_rename,source_scope_capacity_rename,offset_capacity_rename,offset_scope_capacity_rename,offset_depth_capacity_rename,head_original_capacity_rename,offset_original_capacity_rename,head_auxiliary_capacity_rename,offset_auxiliary_capacity_rename,head_path_capacity_rename,offset_path_capacity_rename,offset_standard_capacity_rename,path_capacity_rename,standard_capacity_rename,field_capacity_rename,node_capacity_rename;reflexivity. Qed.
Definition head_conditions G P (HM:derives G (conditions P)) : derives G (head_conditions_f P).
Proof. eapply and_left;exact HM. Defined.
Definition offset_conditions G P (HM:derives G (conditions P)) : derives G (offset_conditions_f P).
Proof. eapply and_left;eapply and_right;exact HM. Defined.
Definition source_path G P (HM:derives G (conditions P)) : derives G (source_path_f P).
Proof. eapply and_left;eapply and_right;eapply and_right;exact HM. Defined.
Definition source_standard G P (HM:derives G (conditions P)) : derives G (source_standard_f P).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;exact HM. Defined.
Definition node_model G P (HM:derives G (conditions P)) : derives G (node_model_f P).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact HM. Defined.
Definition substitution_path G P (HM:derives G (conditions P)) : derives G (substitution_path_f P).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact HM. Defined.
Definition common_original G P (HM:derives G (conditions P)) : derives G (common_original_f P).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact HM. Defined.
Definition common_normal G P (HM:derives G (conditions P)) : derives G (common_normal_f P).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact HM. Defined.
Definition target_path G P (HM:derives G (conditions P)) : derives G (target_path_f P).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact HM. Defined.
Definition target_standard G P (HM:derives G (conditions P)) : derives G (target_standard_f P).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact HM. Defined.
Definition head_capacity G P (HM:derives G (conditions P)) : derives G (head_capacity_f P).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact HM. Defined.
Definition weak_scope_capacity G P (HM:derives G (conditions P)) : derives G (weak_scope_capacity_f P).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact HM. Defined.
Definition path_scope_capacity G P (HM:derives G (conditions P)) : derives G (path_scope_capacity_f P).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact HM. Defined.
Definition source_scope_capacity G P (HM:derives G (conditions P)) : derives G (source_scope_capacity_f P).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact HM. Defined.
Definition offset_capacity G P (HM:derives G (conditions P)) : derives G (offset_capacity_f P).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact HM. Defined.
Definition offset_scope_capacity G P (HM:derives G (conditions P)) : derives G (offset_scope_capacity_f P).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact HM. Defined.
Definition offset_depth_capacity G P (HM:derives G (conditions P)) : derives G (offset_depth_capacity_f P).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact HM. Defined.
Definition head_original_capacity G P (HM:derives G (conditions P)) : derives G (head_original_capacity_f P).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact HM. Defined.
Definition offset_original_capacity G P (HM:derives G (conditions P)) : derives G (offset_original_capacity_f P).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact HM. Defined.
Definition head_auxiliary_capacity G P (HM:derives G (conditions P)) : derives G (head_auxiliary_capacity_f P).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact HM. Defined.
Definition offset_auxiliary_capacity G P (HM:derives G (conditions P)) : derives G (offset_auxiliary_capacity_f P).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact HM. Defined.
Definition head_path_capacity G P (HM:derives G (conditions P)) : derives G (head_path_capacity_f P).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact HM. Defined.
Definition offset_path_capacity G P (HM:derives G (conditions P)) : derives G (offset_path_capacity_f P).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact HM. Defined.
Definition offset_standard_capacity G P (HM:derives G (conditions P)) : derives G (offset_standard_capacity_f P).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact HM. Defined.
Definition path_capacity G P (HM:derives G (conditions P)) : derives G (path_capacity_f P).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact HM. Defined.
Definition standard_capacity G P (HM:derives G (conditions P)) : derives G (standard_capacity_f P).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact HM. Defined.
Definition field_capacity G P (HM:derives G (conditions P)) : derives G (field_capacity_f P).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact HM. Defined.
Definition node_capacity G P (HM:derives G (conditions P)) : derives G (node_capacity_f P).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact HM. Defined.

End ArithmeticCountedSubstitutionSetup.
