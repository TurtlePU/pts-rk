(** Bounded agreement between a genuine weak-head target and any accepted normal step, across different finite carriers. All four varying fields are bounded by the sum of the source carriers; those bounds follow from the two actual accepted facts. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticNormalizedFacts ArithmeticNormalizedProgram ArithmeticNormalStepProgram.
Module ArithmeticWeakNormalSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors .
Definition point B N V Q n t d u v:=Imp (ArithmeticNormalizedFacts.fact N (Succ B) ArithmeticNormalizedProgram.WeakTarget [n;t;d;u])
 (Imp (ArithmeticNormalStepProgram.fact V Q ArithmeticNormalStepProgram.Step [n;t;v]) (Eq u v)).
Definition at_code B N V Q t:=alls 4 (Add B V) (point (up 4 B) (up 4 N) (up 4 V) (up 4 Q) (Var 3) (up 4 t) (Var 2) (Var 1) (Var 0)).
Definition property B N V Q:=at_code (shift_term B) (shift_term N) (shift_term V) (shift_term Q) (Var 0).
Lemma point_bounded B N V Q n t d u v : bounded (point B N V Q n t d u v).
Proof. apply bounded_imp;[apply ArithmeticNormalizedFacts.fact_bounded|apply bounded_imp;[apply ArithmeticNormalStepProgram.fact_bounded|constructor]]. Qed.
Lemma at_bounded B N V Q t : bounded (at_code B N V Q t).
Proof. apply alls_bounded,point_bounded. Qed.
Lemma point_rename B N V Q n t d u v f : rename_formula f (point B N V Q n t d u v)=point (rename_term f B) (rename_term f N) (rename_term f V) (rename_term f Q) (rename_term f n) (rename_term f t) (rename_term f d) (rename_term f u) (rename_term f v).
Proof. unfold point;cbn [rename_formula];rewrite ArithmeticNormalizedFacts.fact_rename,ArithmeticNormalStepProgram.fact_rename;reflexivity. Qed.
Lemma at_rename B N V Q t f : rename_formula f (at_code B N V Q t)=at_code (rename_term f B) (rename_term f N) (rename_term f V) (rename_term f Q) (rename_term f t).
Proof. unfold at_code;rewrite all_block_rename,point_rename,!up_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma point_subst B N V Q n t d u v f : subst_formula f (point B N V Q n t d u v)=point (subst_term f B) (subst_term f N) (subst_term f V) (subst_term f Q) (subst_term f n) (subst_term f t) (subst_term f d) (subst_term f u) (subst_term f v).
Proof. unfold point;cbn [subst_formula];unfold ArithmeticNormalizedFacts.fact;rewrite ArithmeticCheckerFacts.fact_subst,ArithmeticNormalStepProgram.fact_subst;reflexivity. Qed.
Lemma at_subst B N V Q t f : subst_formula f (at_code B N V Q t)=at_code (subst_term f B) (subst_term f N) (subst_term f V) (subst_term f Q) (subst_term f t).
Proof. unfold at_code;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,!lifted_up;cbn [subst_term lifts lift_subst];reflexivity. Qed.
Lemma property_inst B N V Q t : inst t (property B N V Q)=at_code B N V Q t.
Proof. unfold property,inst;rewrite at_subst,!instantiate_shift_term;reflexivity. Qed.
Lemma property_rename B N V Q f : rename_formula (lift_rename f) (property B N V Q)=property (rename_term f B) (rename_term f N) (rename_term f V) (rename_term f Q).
Proof. unfold property;rewrite at_rename,!rename_shift;reflexivity. Qed.
Lemma past_property B N V Q : past (property B N V Q)=before (property (shift_term B) (shift_term N) (shift_term V) (shift_term Q)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Definition use_at G B N V Q n t d u v (HA:derives G (at_code B N V Q t))
 (HW:derives G (ArithmeticNormalizedFacts.fact N (Succ B) ArithmeticNormalizedProgram.WeakTarget [n;t;d;u]))
 (HS:derives G (ArithmeticNormalStepProgram.fact V Q ArithmeticNormalStepProgram.Step [n;t;v])) : derives G (Eq u v).
Proof.
 pose (values:=fun i=>match i with 0=>v|1=>u|2=>d|_=>n end).
 assert (HB:forall i,i<4->derives G (Le (values i) (Add B V))).
 { intros [|[|[|[|i]]]] HI;try lia;unfold values.
   - eapply transitive;[apply reflects;exact (field_bound G Q (Succ V) Context [n;t;v] 2 HS)|apply extend_left].
   - eapply transitive;[apply reflects;exact (field_bound G N (Succ B) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.WeakTarget) [n;t;d;u] 3 HW)|apply extend_right].
   - eapply transitive;[apply reflects;exact (field_bound G N (Succ B) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.WeakTarget) [n;t;d;u] 2 HW)|apply extend_right].
   - eapply transitive;[apply reflects;exact (field_bound G N (Succ B) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.WeakTarget) [n;t;d;u] 0 HW)|apply extend_right]. }
 pose proof (assigned 4 G (Add B V) _ values HB HA) as H;rewrite point_subst,!assign_up in H;exact (imp_elim _ _ _ (imp_elim _ _ _ H HW) HS).
Defined.
Definition prior_value G B N V Q t s (HP:derives G (before (property B N V Q) t)) (HE:derives G (Le (Succ s) t)) : derives G (at_code B N V Q s).
Proof. pose proof (use_row G _ t s HP HE) as H;rewrite property_inst in H;exact H. Defined.

End ArithmeticWeakNormalSyntax.
