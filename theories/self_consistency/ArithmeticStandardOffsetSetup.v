(** Original and target counted Standard models over the accepted head-offset setup. Scope recovery uses the existing explicit numerical bounds. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticHeadOffsetSetup ArithmeticHeadOffsetBounds ArithmeticWeakOffsetSetup ArithmeticHeadPathProgram ArithmeticStandardProgram ArithmeticReadbackScopeBounds.
Module ArithmeticStandardOffsetSetup.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors .
Record parameters:=StandardOffsetParameters {
 head_setup:ArithmeticHeadOffsetSetup.parameters;
 old_path_bound:term;
 old_path_table:term;
 old_standard_bound:term;
 old_standard_table:term;
 new_path_bound:term;
 new_path_table:term;
 new_standard_bound:term;
 new_standard_table:term
}.
Definition map_parameters (f:term->term) P:=StandardOffsetParameters (ArithmeticHeadOffsetSetup.map_parameters f (head_setup P)) (f (old_path_bound P)) (f (old_path_table P)) (f (old_standard_bound P)) (f (old_standard_table P)) (f (new_path_bound P)) (f (new_path_table P)) (f (new_standard_bound P)) (f (new_standard_table P)).
Lemma map_parameters_ext P f g (H:forall t,f t=g t) : map_parameters f P=map_parameters g P.
Proof. destruct P;unfold map_parameters;cbn [head_setup old_path_bound old_path_table old_standard_bound old_standard_table new_path_bound new_path_table new_standard_bound new_standard_table];rewrite (ArithmeticHeadOffsetSetup.map_parameters_ext _ f g H);repeat rewrite H;reflexivity. Qed.
Lemma map_parameters_compose P f g : map_parameters f (map_parameters g P)=map_parameters (fun t=>f (g t)) P.
Proof. destruct P;unfold map_parameters;cbn [head_setup old_path_bound old_path_table old_standard_bound old_standard_table new_path_bound new_path_table new_standard_bound new_standard_table];rewrite ArithmeticHeadOffsetSetup.map_parameters_compose;reflexivity. Qed.
Lemma map_parameters_identity P : map_parameters (fun t=>t) P=P.
Proof. destruct P;unfold map_parameters;cbn [head_setup old_path_bound old_path_table old_standard_bound old_standard_table new_path_bound new_path_table new_standard_bound new_standard_table];rewrite ArithmeticHeadOffsetSetup.map_parameters_identity;reflexivity. Qed.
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
Definition src_bound P:=ArithmeticHeadOffsetSetup.source_bound (head_setup P).
Definition src_original P:=ArithmeticHeadOffsetSetup.source_table (head_setup P).
Definition src_aux P:=ArithmeticHeadOffsetSetup.source_aux (head_setup P).
Definition scope_bound P:=ArithmeticHeadOffsetSetup.input_bound (head_setup P).
Definition scope_table P:=ArithmeticHeadOffsetSetup.input_table (head_setup P).
Definition offset_bound P:=ArithmeticHeadOffsetSetup.offset_bound (head_setup P).
Definition offset_table P:=ArithmeticHeadOffsetSetup.offset_table (head_setup P).
Definition out_aux_bound P:=ArithmeticHeadOffsetSetup.out_aux_bound (head_setup P).
Definition out_aux P:=ArithmeticHeadOffsetSetup.out_aux (head_setup P).
Definition weak_setup P:=ArithmeticHeadOffsetSetup.weak_setup (head_setup P).
Definition offset_syntax P:=ArithmeticWeakOffsetSetup.offset_syntax (weak_setup P).
Lemma head_rename P f : ArithmeticHeadOffsetSetup.rename_parameters f (head_setup P)=head_setup (rename_parameters f P).
Proof. reflexivity. Qed.
Lemma head_subst P f : ArithmeticHeadOffsetSetup.subst_parameters f (head_setup P)=head_setup (subst_parameters f P).
Proof. reflexivity. Qed.
Definition insertion_conditions_f P:=ArithmeticHeadOffsetSetup.conditions (head_setup P).
Lemma insertion_conditions_rename P f : rename_formula f (insertion_conditions_f P)=insertion_conditions_f (rename_parameters f P).
Proof. unfold insertion_conditions_f;rewrite ArithmeticHeadOffsetSetup.conditions_rename,head_rename;reflexivity. Qed.
Definition source_path_f P:=ArithmeticHeadPathProgram.model (old_path_bound P) (src_aux P) (Succ (src_bound P)) (old_path_table P).
Lemma source_path_rename P f : rename_formula f (source_path_f P)=source_path_f (rename_parameters f P).
Proof. unfold source_path_f;cbn [rename_formula];rewrite ArithmeticHeadPathProgram.model_rename;reflexivity. Qed.
Definition source_standard_f P:=ArithmeticStandardProgram.model (old_standard_bound P) (old_path_table P) (Succ (old_path_bound P)) (old_standard_table P).
Lemma source_standard_rename P f : rename_formula f (source_standard_f P)=source_standard_f (rename_parameters f P).
Proof. unfold source_standard_f;cbn [rename_formula];rewrite ArithmeticStandardProgram.model_rename;reflexivity. Qed.
Definition target_path_f P:=ArithmeticHeadPathProgram.model (new_path_bound P) (out_aux P) (Succ (out_aux_bound P)) (new_path_table P).
Lemma target_path_rename P f : rename_formula f (target_path_f P)=target_path_f (rename_parameters f P).
Proof. unfold target_path_f;cbn [rename_formula];rewrite ArithmeticHeadPathProgram.model_rename;reflexivity. Qed.
Definition target_standard_f P:=ArithmeticStandardProgram.model (new_standard_bound P) (new_path_table P) (Succ (new_path_bound P)) (new_standard_table P).
Lemma target_standard_rename P f : rename_formula f (target_standard_f P)=target_standard_f (rename_parameters f P).
Proof. unfold target_standard_f;cbn [rename_formula];rewrite ArithmeticStandardProgram.model_rename;reflexivity. Qed.
Definition path_capacity_f P:=Le (ArithmeticHeadOffsetBounds.limit (head_setup P) (old_path_bound P)) (new_path_bound P).
Lemma path_capacity_rename P f : rename_formula f (path_capacity_f P)=path_capacity_f (rename_parameters f P).
Proof. unfold path_capacity_f;cbn [rename_formula];rewrite ArithmeticHeadOffsetBounds.limit_rename,head_rename;reflexivity. Qed.
Definition standard_capacity_f P:=Le (ArithmeticHeadOffsetBounds.limit (head_setup P) (old_standard_bound P)) (new_standard_bound P).
Lemma standard_capacity_rename P f : rename_formula f (standard_capacity_f P)=standard_capacity_f (rename_parameters f P).
Proof. unfold standard_capacity_f;cbn [rename_formula];rewrite ArithmeticHeadOffsetBounds.limit_rename,head_rename;reflexivity. Qed.
Definition scope_capacity_f P:=Le (ArithmeticReadbackScopeBounds.limit Zero (old_path_bound P)) (scope_bound P).
Lemma scope_capacity_rename P f : rename_formula f (scope_capacity_f P)=scope_capacity_f (rename_parameters f P).
Proof. unfold scope_capacity_f;cbn [rename_formula];rewrite ArithmeticReadbackScopeBounds.limit_rename;reflexivity. Qed.
Definition weak_scope_capacity_f P:=Le (ArithmeticReadbackScopeBounds.limit (src_bound P) (src_bound P)) (scope_bound P).
Lemma weak_scope_capacity_rename P f : rename_formula f (weak_scope_capacity_f P)=weak_scope_capacity_f (rename_parameters f P).
Proof. unfold weak_scope_capacity_f;cbn [rename_formula];rewrite ArithmeticReadbackScopeBounds.limit_rename;reflexivity. Qed.
Definition conditions P:=And (insertion_conditions_f P) (And (source_path_f P) (And (source_standard_f P) (And (target_path_f P) (And (target_standard_f P) (And (path_capacity_f P) (And (standard_capacity_f P) (And (scope_capacity_f P) (And (weak_scope_capacity_f P) (Eq Zero Zero))))))))).
Lemma conditions_rename P f : rename_formula f (conditions P)=conditions (rename_parameters f P).
Proof. unfold conditions;cbn [rename_formula];rewrite insertion_conditions_rename,source_path_rename,source_standard_rename,target_path_rename,target_standard_rename,path_capacity_rename,standard_capacity_rename,scope_capacity_rename,weak_scope_capacity_rename;reflexivity. Qed.
Definition insertion_conditions G P (HM:derives G (conditions P)) : derives G (insertion_conditions_f P).
Proof. eapply and_left;exact HM. Defined.
Definition source_path G P (HM:derives G (conditions P)) : derives G (source_path_f P).
Proof. eapply and_left;eapply and_right;exact HM. Defined.
Definition source_standard G P (HM:derives G (conditions P)) : derives G (source_standard_f P).
Proof. eapply and_left;eapply and_right;eapply and_right;exact HM. Defined.
Definition target_path G P (HM:derives G (conditions P)) : derives G (target_path_f P).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;exact HM. Defined.
Definition target_standard G P (HM:derives G (conditions P)) : derives G (target_standard_f P).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact HM. Defined.
Definition path_capacity G P (HM:derives G (conditions P)) : derives G (path_capacity_f P).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact HM. Defined.
Definition standard_capacity G P (HM:derives G (conditions P)) : derives G (standard_capacity_f P).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact HM. Defined.
Definition scope_capacity G P (HM:derives G (conditions P)) : derives G (scope_capacity_f P).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact HM. Defined.
Definition weak_scope_capacity G P (HM:derives G (conditions P)) : derives G (weak_scope_capacity_f P).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact HM. Defined.

End ArithmeticStandardOffsetSetup.
