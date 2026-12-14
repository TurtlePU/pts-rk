(** Fixed source, compact and completion models for original substitution interchange. Both raw-substitution packages are static model data; all dynamic replacement scopes will be proved from actual facts. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticRawSubstitutionSetup ArithmeticRawSubstitutionStatic ArithmeticScopeCarrier ArithmeticSubstitutionTransportCarrier.
Module ArithmeticSubstitutionInterchangeSetup.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors .
Record parameters:=SubstitutionInterchangeParameters {
 source_bound:term;source_table:term;
 compact_setup:ArithmeticRawSubstitutionSetup.parameters;
 cancellation_setup:ArithmeticRawSubstitutionSetup.parameters;
 lift_bound:term;lift_table:term
}.
Definition map_parameters (f:term->term) P:=SubstitutionInterchangeParameters
 (f (source_bound P)) (f (source_table P))
 (ArithmeticRawSubstitutionSetup.map_parameters f (compact_setup P))
 (ArithmeticRawSubstitutionSetup.map_parameters f (cancellation_setup P))
 (f (lift_bound P)) (f (lift_table P)).
Lemma map_parameters_ext P f g (H:forall t,f t=g t) : map_parameters f P=map_parameters g P.
Proof. destruct P;unfold map_parameters;cbn [source_bound source_table compact_setup cancellation_setup lift_bound lift_table];f_equal;try apply H;apply ArithmeticRawSubstitutionSetup.map_parameters_ext;exact H. Qed.
Lemma map_parameters_compose P f g : map_parameters f (map_parameters g P)=map_parameters (fun t=>f (g t)) P.
Proof. destruct P;unfold map_parameters;cbn [source_bound source_table compact_setup cancellation_setup lift_bound lift_table];rewrite !ArithmeticRawSubstitutionSetup.map_parameters_compose;reflexivity. Qed.
Lemma map_parameters_identity P : map_parameters (fun t=>t) P=P.
Proof. destruct P;unfold map_parameters;cbn [source_bound source_table compact_setup cancellation_setup lift_bound lift_table];rewrite !ArithmeticRawSubstitutionSetup.map_parameters_identity;reflexivity. Qed.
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

Lemma parameters_lift P f : subst_parameters (lift_subst f) (rename_parameters Datatypes.S P)=rename_parameters Datatypes.S (subst_parameters f P).
Proof. unfold subst_parameters,rename_parameters;rewrite !map_parameters_compose;apply map_parameters_ext;intro x;apply lift_shift. Qed.
Definition input_bound P:=ArithmeticRawSubstitutionSetup.source_bound (compact_setup P).
Definition input_table P:=ArithmeticRawSubstitutionSetup.source_table (compact_setup P).
Definition compact_bound P:=ArithmeticRawSubstitutionSetup.target_bound (compact_setup P).
Definition compact_table P:=ArithmeticRawSubstitutionSetup.target_table (compact_setup P).
Definition lift_scope_bound P:=ArithmeticRawSubstitutionSetup.source_bound (cancellation_setup P).
Definition lift_scope_table P:=ArithmeticRawSubstitutionSetup.source_table (cancellation_setup P).
Definition output_bound P:=ArithmeticRawSubstitutionSetup.target_bound (cancellation_setup P).
Definition output_table P:=ArithmeticRawSubstitutionSetup.target_table (cancellation_setup P).
Lemma compact_setup_rename P f : ArithmeticRawSubstitutionSetup.rename_parameters f (compact_setup P)=compact_setup (rename_parameters f P).
Proof. reflexivity. Qed.
Lemma compact_setup_subst P f : ArithmeticRawSubstitutionSetup.subst_parameters f (compact_setup P)=compact_setup (subst_parameters f P).
Proof. reflexivity. Qed.
Lemma cancellation_setup_rename P f : ArithmeticRawSubstitutionSetup.rename_parameters f (cancellation_setup P)=cancellation_setup (rename_parameters f P).
Proof. reflexivity. Qed.
Lemma cancellation_setup_subst P f : ArithmeticRawSubstitutionSetup.subst_parameters f (cancellation_setup P)=cancellation_setup (subst_parameters f P).
Proof. reflexivity. Qed.
Definition conditions P:=And (ArithmeticRawSubstitutionStatic.static (compact_setup P)) (And (ArithmeticRawSubstitutionStatic.static (cancellation_setup P)) (And (model (source_bound P) (source_table P) (Succ (source_bound P))) (And (model (lift_bound P) (lift_table P) (Succ (lift_bound P))) (And (Le (ArithmeticScopeCarrier.scope_limit (source_bound P)) (input_bound P)) (And (Le (ArithmeticScopeCarrier.scope_limit (compact_bound P)) (lift_scope_bound P)) (And (Le (ArithmeticShiftEnvelopes.limit (lift_scope_bound P)) (lift_bound P)) (And (Le (ArithmeticSubstitutionTransportCarrier.limit (lift_bound P)) (output_bound P)) (Eq Zero Zero)))))))).
Lemma conditions_rename P f : rename_formula f (conditions P)=conditions (rename_parameters f P).
Proof. unfold conditions;cbn [rename_formula];rewrite !ArithmeticRawSubstitutionStatic.static_rename,compact_setup_rename,cancellation_setup_rename,!model_rename,ArithmeticScopeCarrier.scope_limit_rename,ArithmeticShiftEnvelopes.limit_rename,ArithmeticSubstitutionTransportCarrier.limit_rename;rewrite ArithmeticScopeCarrier.scope_limit_rename;reflexivity. Qed.
Definition compact_static G P (H:derives G (conditions P)) : derives G (ArithmeticRawSubstitutionStatic.static (compact_setup P)).
Proof. exact (and_left _ _ _ H). Defined.
Definition cancellation_static G P (H:derives G (conditions P)) : derives G (ArithmeticRawSubstitutionStatic.static (cancellation_setup P)).
Proof. eapply and_right in H; exact (and_left _ _ _ H). Defined.
Definition source_model G P (H:derives G (conditions P)) : derives G (model (source_bound P) (source_table P) (Succ (source_bound P))).
Proof. eapply and_right in H; eapply and_right in H; exact (and_left _ _ _ H). Defined.
Definition lift_model G P (H:derives G (conditions P)) : derives G (model (lift_bound P) (lift_table P) (Succ (lift_bound P))).
Proof. eapply and_right in H; eapply and_right in H; eapply and_right in H; exact (and_left _ _ _ H). Defined.
Definition input_capacity G P (H:derives G (conditions P)) : derives G (Le (ArithmeticScopeCarrier.scope_limit (source_bound P)) (input_bound P)).
Proof. eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; exact (and_left _ _ _ H). Defined.
Definition lift_scope_capacity G P (H:derives G (conditions P)) : derives G (Le (ArithmeticScopeCarrier.scope_limit (compact_bound P)) (lift_scope_bound P)).
Proof. eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; exact (and_left _ _ _ H). Defined.
Definition lift_capacity G P (H:derives G (conditions P)) : derives G (Le (ArithmeticShiftEnvelopes.limit (lift_scope_bound P)) (lift_bound P)).
Proof. eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; exact (and_left _ _ _ H). Defined.
Definition output_capacity G P (H:derives G (conditions P)) : derives G (Le (ArithmeticSubstitutionTransportCarrier.limit (lift_bound P)) (output_bound P)).
Proof. eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; exact (and_left _ _ _ H). Defined.
Definition input_model G P (HM:derives G (conditions P)) : derives G (model (input_bound P) (input_table P) (Succ (input_bound P))).
Proof. exact (ArithmeticRawSubstitutionStatic.source_model G (compact_setup P) (compact_static G P HM)). Defined.
Definition compact_model G P (HM:derives G (conditions P)) : derives G (model (compact_bound P) (compact_table P) (Succ (compact_bound P))).
Proof. exact (ArithmeticRawSubstitutionStatic.target_model G (compact_setup P) (compact_static G P HM)). Defined.
Definition lift_scope_model G P (HM:derives G (conditions P)) : derives G (model (lift_scope_bound P) (lift_scope_table P) (Succ (lift_scope_bound P))).
Proof. exact (ArithmeticRawSubstitutionStatic.source_model G (cancellation_setup P) (cancellation_static G P HM)). Defined.
Definition output_model G P (HM:derives G (conditions P)) : derives G (model (output_bound P) (output_table P) (Succ (output_bound P))).
Proof. exact (ArithmeticRawSubstitutionStatic.target_model G (cancellation_setup P) (cancellation_static G P HM)). Defined.

End ArithmeticSubstitutionInterchangeSetup.
