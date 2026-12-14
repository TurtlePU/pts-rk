(** Original models and explicit numerical capacities for raw substitution. The fixed replacement is scoped; no substitution or totality premise is included. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticRawSubstitutionBounds ArithmeticOffsetShiftCoherenceSetup ArithmeticOffsetShiftEnvelopes ArithmeticScopeCarrier ArithmeticSerializationBounds.
Module ArithmeticRawSubstitutionSetup.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors .
Record parameters:=RawSubstitutionParameters {
 source_bound:term;
 source_table:term;
 offset_bound:term;
 offset_syntax:term;
 offset_table:term;
 shift_bound:term;
 shift_table:term;
 scope_bound:term;
 scope_table:term;
 target_bound:term;
 target_table:term;
 replacement_context:term;
 replacement:term
}.
Definition map_parameters (f:term->term) P:=RawSubstitutionParameters (f (source_bound P)) (f (source_table P)) (f (offset_bound P)) (f (offset_syntax P)) (f (offset_table P)) (f (shift_bound P)) (f (shift_table P)) (f (scope_bound P)) (f (scope_table P)) (f (target_bound P)) (f (target_table P)) (f (replacement_context P)) (f (replacement P)).
Lemma map_parameters_ext P f g (H:forall t,f t=g t) : map_parameters f P=map_parameters g P.
Proof. destruct P;unfold map_parameters;cbn [source_bound source_table offset_bound offset_syntax offset_table shift_bound shift_table scope_bound scope_table target_bound target_table replacement_context replacement];repeat rewrite H;reflexivity. Qed.
Lemma map_parameters_compose P f g : map_parameters f (map_parameters g P)=map_parameters (fun t=>f (g t)) P.
Proof. destruct P;reflexivity. Qed.
Lemma map_parameters_identity P : map_parameters (fun t=>t) P=P.
Proof. destruct P;reflexivity. Qed.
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
Definition coherence P:=ArithmeticOffsetShiftCoherenceSetup.OffsetShiftCoherenceParameters (offset_bound P) (shift_bound P) (offset_syntax P) (offset_table P) (shift_table P).
Lemma coherence_rename P f : ArithmeticOffsetShiftCoherenceSetup.rename_parameters f (coherence P)=coherence (rename_parameters f P).
Proof. destruct P;reflexivity. Qed.
Lemma coherence_subst P f : ArithmeticOffsetShiftCoherenceSetup.subst_parameters f (coherence P)=coherence (subst_parameters f P).
Proof. destruct P;reflexivity. Qed.
Definition conditions P:=And (model (source_bound P) (source_table P) (Succ (source_bound P))) (And (ArithmeticOffsetShiftCoherenceSetup.conditions (coherence P)) (And (Le (ArithmeticOffsetShiftEnvelopes.limit (source_bound P)) (offset_bound P)) (And (model (scope_bound P) (scope_table P) (Succ (scope_bound P))) (And (Le (shift_bound P) (scope_bound P)) (And (Le (ArithmeticScopeCarrier.scope_limit (offset_bound P)) (scope_bound P)) (And (model (target_bound P) (target_table P) (Succ (target_bound P))) (And (Le (ArithmeticSerializationBounds.limit (scope_bound P)) (target_bound P)) (And (Le (ArithmeticRawSubstitutionBounds.limit (source_bound P) (offset_bound P)) (target_bound P)) (And (fact (source_table P) (Succ (source_bound P)) Scope [replacement_context P;replacement P]) (Eq Zero Zero)))))))))).
Lemma conditions_rename P f : rename_formula f (conditions P)=conditions (rename_parameters f P).
Proof. destruct P;unfold conditions,rename_parameters,map_parameters;cbn [source_bound source_table offset_bound offset_syntax offset_table shift_bound shift_table scope_bound scope_table target_bound target_table replacement_context replacement rename_formula].
 rewrite !model_rename,ArithmeticOffsetShiftCoherenceSetup.conditions_rename,coherence_rename,ArithmeticOffsetShiftEnvelopes.limit_rename,ArithmeticScopeCarrier.scope_limit_rename,ArithmeticSerializationBounds.limit_rename,ArithmeticRawSubstitutionBounds.limit_rename,fact_rename;reflexivity. Qed.
Definition source_model G P (H:derives G (conditions P)) : derives G (model (source_bound P) (source_table P) (Succ (source_bound P))).
Proof. exact (and_left _ _ _ H). Defined.
Definition coherence_conditions G P (H:derives G (conditions P)) : derives G (ArithmeticOffsetShiftCoherenceSetup.conditions (coherence P)).
Proof. eapply and_right in H; exact (and_left _ _ _ H). Defined.
Definition offset_capacity G P (H:derives G (conditions P)) : derives G (Le (ArithmeticOffsetShiftEnvelopes.limit (source_bound P)) (offset_bound P)).
Proof. eapply and_right in H; eapply and_right in H; exact (and_left _ _ _ H). Defined.
Definition scope_model G P (H:derives G (conditions P)) : derives G (model (scope_bound P) (scope_table P) (Succ (scope_bound P))).
Proof. eapply and_right in H; eapply and_right in H; eapply and_right in H; exact (and_left _ _ _ H). Defined.
Definition shift_capacity G P (H:derives G (conditions P)) : derives G (Le (shift_bound P) (scope_bound P)).
Proof. eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; exact (and_left _ _ _ H). Defined.
Definition scope_capacity G P (H:derives G (conditions P)) : derives G (Le (ArithmeticScopeCarrier.scope_limit (offset_bound P)) (scope_bound P)).
Proof. eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; exact (and_left _ _ _ H). Defined.
Definition target_model G P (H:derives G (conditions P)) : derives G (model (target_bound P) (target_table P) (Succ (target_bound P))).
Proof. eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; exact (and_left _ _ _ H). Defined.
Definition serialization_capacity G P (H:derives G (conditions P)) : derives G (Le (ArithmeticSerializationBounds.limit (scope_bound P)) (target_bound P)).
Proof. eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; exact (and_left _ _ _ H). Defined.
Definition substitution_capacity G P (H:derives G (conditions P)) : derives G (Le (ArithmeticRawSubstitutionBounds.limit (source_bound P) (offset_bound P)) (target_bound P)).
Proof. eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; exact (and_left _ _ _ H). Defined.
Definition replacement_scope G P (H:derives G (conditions P)) : derives G (fact (source_table P) (Succ (source_bound P)) Scope [replacement_context P;replacement P]).
Proof. eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; exact (and_left _ _ _ H). Defined.

End ArithmeticRawSubstitutionSetup.
