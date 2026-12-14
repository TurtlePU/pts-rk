(** Bounded source-code induction for scope preservation by the original seven-clause step graph. The output carrier covers actual context and successor codes; genuine source and target models supply all scope facts. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticOriginalStepProgram ArithmeticScopeCarrier ArithmeticHornModelSubstitution.
Module ArithmeticOriginalStepScopeSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors .
Definition limit B V:=ArithmeticScopeCarrier.scope_limit (Add B V).
Lemma limit_rename B V f : rename_term f (limit B V)=limit (rename_term f B) (rename_term f V).
Proof. unfold limit;rewrite ArithmeticScopeCarrier.scope_limit_rename;reflexivity. Qed.
Lemma limit_subst B V f : subst_term f (limit B V)=limit (subst_term f B) (subst_term f V).
Proof. unfold limit;rewrite ArithmeticScopeCarrier.scope_limit_subst;reflexivity. Qed.
Definition models B R V Q W U:=And (model B R (Succ B)) (And (ArithmeticOriginalStepProgram.model V R (Succ B) Q) (And (model W U (Succ W)) (Le (limit B V) W))).
Definition source_model G B R V Q W U (HM:derives G (models B R V Q W U)) : derives G (model B R (Succ B)).
Proof. eapply and_left;exact HM. Defined.
Definition step_model G B R V Q W U (HM:derives G (models B R V Q W U)) : derives G (ArithmeticOriginalStepProgram.model V R (Succ B) Q).
Proof. eapply and_left;eapply and_right;exact HM. Defined.
Definition target_model G B R V Q W U (HM:derives G (models B R V Q W U)) : derives G (model W U (Succ W)).
Proof. eapply and_left;eapply and_right;eapply and_right;exact HM. Defined.
Definition capacity G B R V Q W U (HM:derives G (models B R V Q W U)) : derives G (Le (limit B V) W).
Proof. eapply and_right;eapply and_right;eapply and_right;exact HM. Defined.
Lemma models_rename B R V Q W U f : rename_formula f (models B R V Q W U)=models (rename_term f B) (rename_term f R) (rename_term f V) (rename_term f Q) (rename_term f W) (rename_term f U).
Proof. unfold models;cbn [rename_formula];rewrite !model_rename,ArithmeticOriginalStepProgram.model_rename;cbn [rename_term];rewrite limit_rename;reflexivity. Qed.
Lemma models_subst B R V Q W U f : subst_formula f (models B R V Q W U)=models (subst_term f B) (subst_term f R) (subst_term f V) (subst_term f Q) (subst_term f W) (subst_term f U).
Proof. unfold models;cbn [subst_formula];rewrite !ArithmeticHornModelSubstitution.original_model_subst,ArithmeticOriginalStepProgram.model_subst;cbn [subst_term];rewrite limit_subst;reflexivity. Qed.
Lemma models_bounded B R V Q W U : bounded (models B R V Q W U).
Proof. unfold models;apply bounded_and;[apply ArithmeticHornModelSubstitution.original_model_bounded|apply bounded_and;[apply ArithmeticOriginalStepProgram.model_bounded|apply bounded_and;[apply ArithmeticHornModelSubstitution.original_model_bounded|constructor]]]. Qed.
Definition small_capacity G B R V Q W U (HM:derives G (models B R V Q W U)) : derives G (Le (ArithmeticScopeCarrier.scope_limit B) W).
Proof. eapply transitive;[apply ArithmeticScopeCarrier.field_limit;apply extend_right|exact (capacity G B R V Q W U HM)]. Defined.
Definition source_included G B R V Q W U (HM:derives G (models B R V Q W U)) : derives G (Le B W).
Proof. apply ArithmeticScopeCarrier.carrier_bound;exact (small_capacity G B R V Q W U HM). Defined.
Definition export_scope G B R V Q W U n t (HM:derives G (models B R V Q W U)) (HS:derives G (fact R (Succ B) Scope [n;t])) : derives G (fact U (Succ W) Scope [n;t]).
Proof. exact (ArithmeticScopeCarrier.lift_fact G B W R U Scope [n;t] (small_capacity G B R V Q W U HM) (source_model G B R V Q W U HM) (target_model G B R V Q W U HM) HS). Defined.
Definition output_bound G B R V Q W U n t u (HM:derives G (models B R V Q W U)) (HS:derives G (fact R (Succ B) Scope [n;t])) (HE:derives G (ArithmeticOriginalStepProgram.fact V Q n t u)) : derives G (Le (invoke Scope [n;u]) W).
Proof.
 eapply transitive;[apply ArithmeticScopeCarrier.field_limit|exact (capacity G B R V Q W U HM)].
 - eapply transitive;[apply reflects;exact (field_bound G R (Succ B) Scope [n;t] 0 HS)|apply extend_right].
 - eapply transitive;[apply reflects;exact (field_bound G Q (Succ V) Context [n;t;u] 2 HE)|apply ArithmeticDigitBounds.extend_left].
Defined.
Definition point B R V Q W U t n u:=Imp (fact R (Succ B) Scope [n;t]) (Imp (ArithmeticOriginalStepProgram.fact V Q n t u) (fact U (Succ W) Scope [n;u])).
Definition at_code B R V Q W U t:=alls 2 (Add B V) (point (up 2 B) (up 2 R) (up 2 V) (up 2 Q) (up 2 W) (up 2 U) (up 2 t) (Var 1) (Var 0)).
Definition property B R V Q W U:=at_code (shift_term B) (shift_term R) (shift_term V) (shift_term Q) (shift_term W) (shift_term U) (Var 0).
Lemma point_bounded B R V Q W U t n u : bounded (point B R V Q W U t n u).
Proof. apply bounded_imp;[apply fact_bounded|apply bounded_imp;[apply ArithmeticOriginalStepProgram.fact_bounded|apply fact_bounded]]. Qed.
Lemma at_bounded B R V Q W U t : bounded (at_code B R V Q W U t).
Proof. apply alls_bounded,point_bounded. Qed.
Lemma point_rename B R V Q W U t n u f : rename_formula f (point B R V Q W U t n u)=point (rename_term f B) (rename_term f R) (rename_term f V) (rename_term f Q) (rename_term f W) (rename_term f U) (rename_term f t) (rename_term f n) (rename_term f u).
Proof. unfold point;cbn [rename_formula];rewrite !fact_rename,ArithmeticOriginalStepProgram.fact_rename;reflexivity. Qed.
Lemma at_rename B R V Q W U t f : rename_formula f (at_code B R V Q W U t)=at_code (rename_term f B) (rename_term f R) (rename_term f V) (rename_term f Q) (rename_term f W) (rename_term f U) (rename_term f t).
Proof. unfold at_code;rewrite all_block_rename,point_rename,!up_rename;cbn [rename_term lift_many lift_rename lifts lift_subst];reflexivity. Qed.
Lemma point_subst B R V Q W U t n u f : subst_formula f (point B R V Q W U t n u)=point (subst_term f B) (subst_term f R) (subst_term f V) (subst_term f Q) (subst_term f W) (subst_term f U) (subst_term f t) (subst_term f n) (subst_term f u).
Proof. unfold point;cbn [subst_formula];rewrite !fact_subst,ArithmeticOriginalStepProgram.fact_subst;reflexivity. Qed.
Lemma at_subst B R V Q W U t f : subst_formula f (at_code B R V Q W U t)=at_code (subst_term f B) (subst_term f R) (subst_term f V) (subst_term f Q) (subst_term f W) (subst_term f U) (subst_term f t).
Proof. unfold at_code;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,!lifted_up;cbn [subst_term lift_many lift_rename lifts lift_subst];reflexivity. Qed.
Lemma property_inst B R V Q W U t : inst t (property B R V Q W U)=at_code B R V Q W U t.
Proof. unfold property,inst;rewrite at_subst,!instantiate_shift_term;reflexivity. Qed.
Lemma property_rename B R V Q W U f : rename_formula (lift_rename f) (property B R V Q W U)=property (rename_term f B) (rename_term f R) (rename_term f V) (rename_term f Q) (rename_term f W) (rename_term f U).
Proof. unfold property;rewrite at_rename,!rename_shift;reflexivity. Qed.
Lemma past_property B R V Q W U : past (property B R V Q W U)=before (property (shift_term B) (shift_term R) (shift_term V) (shift_term Q) (shift_term W) (shift_term U)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Definition use_at G B R V Q W U t n u (HA:derives G (at_code B R V Q W U t)) (HS:derives G (fact R (Succ B) Scope [n;t])) (HE:derives G (ArithmeticOriginalStepProgram.fact V Q n t u)) : derives G (fact U (Succ W) Scope [n;u]).
Proof.
 pose (a:=fun i=>match i with 0=>u|_=>n end).
 assert (HB:forall i,i<2->derives G (Le (a i) (Add B V))).
 { intros [|[|i]] HI;try lia;unfold a.
 - eapply transitive;[apply reflects;exact (field_bound G Q (Succ V) Context [n;t;u] 2 HE)|apply ArithmeticDigitBounds.extend_left].
 - eapply transitive;[apply reflects;exact (field_bound G R (Succ B) Scope [n;t] 0 HS)|apply extend_right]. }
 pose proof (assigned 2 G (Add B V) _ a HB HA) as H;rewrite point_subst,!assign_up in H.
 exact (imp_elim _ _ _ (imp_elim _ _ _ H HS) HE).
Defined.
Definition prior_value G B R V Q W U t a (HP:derives G (before (property B R V Q W U) t)) (HA:derives G (Le (Succ a) t)) : derives G (at_code B R V Q W U a).
Proof. pose proof (use_row G _ t a HP HA) as H;rewrite property_inst in H;exact H. Defined.

End ArithmeticOriginalStepScopeSyntax.
