(** Original and normalized finite models for bounded offset transport of weak reduction. Substitution transport and all scope bounds use one fixed setup. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticOffsetSubstitutionSetup ArithmeticOffsetShiftCoherenceSetup ArithmeticOffsetShiftProgram ArithmeticNormalizedFacts ArithmeticNormalizedProgram.
Module ArithmeticWeakOffsetSetup.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticNormalizedProgram.ArithmeticNormalizedProgram.
Record parameters:=WeakOffsetParameters {
 substitution_setup:ArithmeticOffsetSubstitutionSetup.parameters;
 src_aux:term;out_aux_bound:term;out_aux:term
}.
Definition map_parameters (f:term->term) P:=WeakOffsetParameters
 (ArithmeticOffsetSubstitutionSetup.map_parameters f (substitution_setup P)) (f (src_aux P)) (f (out_aux_bound P)) (f (out_aux P)).
Lemma map_parameters_ext P f g (H:forall t,f t=g t) : map_parameters f P=map_parameters g P.
Proof. destruct P;unfold map_parameters;cbn [substitution_setup src_aux out_aux_bound out_aux];f_equal;try apply H;apply ArithmeticOffsetSubstitutionSetup.map_parameters_ext;exact H. Qed.
Lemma map_parameters_compose P f g : map_parameters f (map_parameters g P)=map_parameters (fun t=>f (g t)) P.
Proof. destruct P;unfold map_parameters;cbn [substitution_setup src_aux out_aux_bound out_aux];rewrite ArithmeticOffsetSubstitutionSetup.map_parameters_compose;reflexivity. Qed.
Lemma map_parameters_identity P : map_parameters (fun t=>t) P=P.
Proof. destruct P;unfold map_parameters;cbn [substitution_setup src_aux out_aux_bound out_aux];rewrite ArithmeticOffsetSubstitutionSetup.map_parameters_identity;reflexivity. Qed.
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
Lemma parameters_shift P f : rename_parameters (lift_rename f) (rename_parameters Datatypes.S P)=rename_parameters Datatypes.S (rename_parameters f P).
Proof. unfold rename_parameters;rewrite !map_parameters_compose;apply map_parameters_ext;intro x;apply rename_shift. Qed.
Lemma parameters_lift P f : subst_parameters (lift_subst f) (rename_parameters Datatypes.S P)=rename_parameters Datatypes.S (subst_parameters f P).
Proof. unfold subst_parameters,rename_parameters;rewrite !map_parameters_compose;apply map_parameters_ext;intro x;apply lift_shift. Qed.
Definition src_bound P:=ArithmeticOffsetSubstitutionSetup.source_bound (substitution_setup P).
Definition src_original P:=ArithmeticOffsetSubstitutionSetup.source_table (substitution_setup P).
Definition out_bound P:=ArithmeticOffsetSubstitutionSetup.target_bound (substitution_setup P).
Definition out_original P:=ArithmeticOffsetSubstitutionSetup.target_table (substitution_setup P).
Lemma substitution_setup_rename P f : ArithmeticOffsetSubstitutionSetup.rename_parameters f (substitution_setup P)=substitution_setup (rename_parameters f P).
Proof. reflexivity. Qed.
Lemma substitution_setup_subst P f : ArithmeticOffsetSubstitutionSetup.subst_parameters f (substitution_setup P)=substitution_setup (subst_parameters f P).
Proof. reflexivity. Qed.
Definition offset_bound P:=ArithmeticOffsetSubstitutionSetup.offset_bound (substitution_setup P).
Definition offset_table P:=ArithmeticOffsetSubstitutionSetup.offset_table (substitution_setup P).
Definition offset_syntax P:=ArithmeticOffsetSubstitutionSetup.offset_syntax (substitution_setup P).
Definition auxiliary_limit C O:=Add C (query WeakTarget [Add O O;O;O;O]).
Lemma auxiliary_limit_rename C O f : rename_term f (auxiliary_limit C O)=auxiliary_limit (rename_term f C) (rename_term f O).
Proof. unfold auxiliary_limit,query;cbn [rename_term];rewrite invoke_rename;reflexivity. Qed.
Lemma auxiliary_limit_subst C O f : subst_term f (auxiliary_limit C O)=auxiliary_limit (subst_term f C) (subst_term f O).
Proof. unfold auxiliary_limit,query;cbn [subst_term];rewrite invoke_subst;reflexivity. Qed.
Definition conditions P:=And (ArithmeticOffsetSubstitutionSetup.conditions (substitution_setup P))
 (And (ArithmeticNormalizedFacts.model (src_bound P) (src_original P) (Succ (src_bound P)) (src_aux P) (Succ (src_bound P)))
 (And (ArithmeticNormalizedFacts.model (out_aux_bound P) (out_original P) (Succ (out_bound P)) (out_aux P) (Succ (out_aux_bound P)))
 (Le (auxiliary_limit (src_bound P) (offset_bound P)) (out_aux_bound P)))).
Lemma conditions_rename P f : rename_formula f (conditions P)=conditions (rename_parameters f P).
Proof.
 lazymatch goal with |- _ = ?rhs => change
 (And (rename_formula f (ArithmeticOffsetSubstitutionSetup.conditions (substitution_setup P)))
 (And (rename_formula f (ArithmeticNormalizedFacts.model (src_bound P) (src_original P) (Succ (src_bound P)) (src_aux P) (Succ (src_bound P))))
 (And (rename_formula f (ArithmeticNormalizedFacts.model (out_aux_bound P) (out_original P) (Succ (out_bound P)) (out_aux P) (Succ (out_aux_bound P))))
 (Le (rename_term f (auxiliary_limit (src_bound P) (offset_bound P))) (rename_term f (out_aux_bound P))))) = rhs) end.
 rewrite ArithmeticOffsetSubstitutionSetup.conditions_rename,substitution_setup_rename,!ArithmeticNormalizedFacts.model_rename,auxiliary_limit_rename;reflexivity. Qed.
Definition substitution_conditions G P (H:derives G (conditions P)) : derives G (ArithmeticOffsetSubstitutionSetup.conditions (substitution_setup P)).
Proof. exact (and_left _ _ _ H). Defined.
Definition source_auxiliary G P (H:derives G (conditions P)) : derives G (ArithmeticNormalizedFacts.model (src_bound P) (src_original P) (Succ (src_bound P)) (src_aux P) (Succ (src_bound P))).
Proof. exact (and_left _ _ _ (and_right _ _ _ H)). Defined.
Definition target_auxiliary G P (H:derives G (conditions P)) : derives G (ArithmeticNormalizedFacts.model (out_aux_bound P) (out_original P) (Succ (out_bound P)) (out_aux P) (Succ (out_aux_bound P))).
Proof. exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ H))). Defined.
Definition auxiliary_capacity G P (H:derives G (conditions P)) : derives G (Le (auxiliary_limit (src_bound P) (offset_bound P)) (out_aux_bound P)).
Proof. exact (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ H))). Defined.
Definition source_original G P (H:derives G (conditions P)) : derives G (model (src_bound P) (src_original P) (Succ (src_bound P))).
Proof. exact (ArithmeticOffsetSubstitutionSetup.source_model G (substitution_setup P) (substitution_conditions G P H)). Defined.
Definition target_original G P (H:derives G (conditions P)) : derives G (model (out_bound P) (out_original P) (Succ (out_bound P))).
Proof. exact (ArithmeticOffsetSubstitutionSetup.target_model G (substitution_setup P) (substitution_conditions G P H)). Defined.

Definition offset_model G P (HM:derives G (conditions P)) : derives G (ArithmeticOffsetShiftProgram.model (offset_bound P) (offset_syntax P) (Succ (offset_bound P)) (offset_table P) (Succ (offset_bound P))).
Proof. exact (ArithmeticOffsetShiftCoherenceSetup.offset_model G (ArithmeticOffsetSubstitutionSetup.coherence (substitution_setup P)) (ArithmeticOffsetSubstitutionSetup.coherence_conditions G (substitution_setup P) (substitution_conditions G P HM))). Defined.

End ArithmeticWeakOffsetSetup.
