(** Bounded target-code induction for full quantitative pullback. The original target node count remains an independent certified field, and all five quantified argument bounds come from actual input certificates. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticPullbackInput ArithmeticPullbackSyntax ArithmeticCountedModelBounds.
Module ArithmeticPullbackInduction.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors .

Definition base B:=Add B (ArithmeticCountedModelBounds.nodes B).
Lemma base_rename B f : rename_term f (base B)=base (rename_term f B).
Proof. unfold base;cbn [rename_term];rewrite ArithmeticCountedModelBounds.nodes_rename;reflexivity. Qed.
Lemma base_subst B f : subst_term f (base B)=base (subst_term f B).
Proof. unfold base;cbn [subst_term];rewrite ArithmeticCountedModelBounds.nodes_subst;reflexivity. Qed.
Definition point B R S X T Q D u n t j v z:=Imp (ArithmeticPullbackInput.inputs B R S X T n t j u v z)
 (ArithmeticPullbackSyntax.result B Q D n t u v z j).
Definition at_code B R S X T Q D u:=alls 5 (base B)
 (point (up 5 B) (up 5 R) (up 5 S) (up 5 X) (up 5 T) (up 5 Q) (up 5 D) (up 5 u) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)).
Definition property B R S X T Q D:=at_code (shift_term B) (shift_term R) (shift_term S) (shift_term X) (shift_term T) (shift_term Q) (shift_term D) (Var 0).
Lemma point_bounded B R S X T Q D u n t j v z : bounded (point B R S X T Q D u n t j v z).
Proof. apply bounded_imp;[apply ArithmeticPullbackInput.inputs_bounded|apply ArithmeticPullbackSyntax.result_bounded]. Qed.
Lemma at_bounded B R S X T Q D u : bounded (at_code B R S X T Q D u).
Proof. apply alls_bounded,point_bounded. Qed.
Lemma point_rename B R S X T Q D u n t j v z f : rename_formula f (point B R S X T Q D u n t j v z)=point (rename_term f B) (rename_term f R) (rename_term f S) (rename_term f X) (rename_term f T) (rename_term f Q) (rename_term f D) (rename_term f u) (rename_term f n) (rename_term f t) (rename_term f j) (rename_term f v) (rename_term f z).
Proof. unfold point;cbn [rename_formula];rewrite ArithmeticPullbackInput.inputs_rename,ArithmeticPullbackSyntax.result_rename;reflexivity. Qed.
Lemma at_rename B R S X T Q D u f : rename_formula f (at_code B R S X T Q D u)=at_code (rename_term f B) (rename_term f R) (rename_term f S) (rename_term f X) (rename_term f T) (rename_term f Q) (rename_term f D) (rename_term f u).
Proof. unfold at_code;rewrite all_block_rename,point_rename,base_rename,!up_rename;cbn [rename_term lift_many lift_rename lifts lift_subst];reflexivity. Qed.
Lemma point_subst B R S X T Q D u n t j v z f : subst_formula f (point B R S X T Q D u n t j v z)=point (subst_term f B) (subst_term f R) (subst_term f S) (subst_term f X) (subst_term f T) (subst_term f Q) (subst_term f D) (subst_term f u) (subst_term f n) (subst_term f t) (subst_term f j) (subst_term f v) (subst_term f z).
Proof. unfold point;cbn [subst_formula];rewrite ArithmeticPullbackInput.inputs_subst,ArithmeticPullbackSyntax.result_subst;reflexivity. Qed.
Lemma at_subst B R S X T Q D u f : subst_formula f (at_code B R S X T Q D u)=at_code (subst_term f B) (subst_term f R) (subst_term f S) (subst_term f X) (subst_term f T) (subst_term f Q) (subst_term f D) (subst_term f u).
Proof. unfold at_code;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,base_subst,!lifted_up;cbn [subst_term lift_many lift_rename lifts lift_subst];reflexivity. Qed.

Lemma property_inst B R S X T Q D u : inst u (property B R S X T Q D)=at_code B R S X T Q D u.
Proof. unfold property,inst;rewrite at_subst,!instantiate_shift_term;reflexivity. Qed.
Lemma property_rename B R S X T Q D f : rename_formula (lift_rename f) (property B R S X T Q D)=property (rename_term f B) (rename_term f R) (rename_term f S) (rename_term f X) (rename_term f T) (rename_term f Q) (rename_term f D).
Proof. unfold property;rewrite at_rename,!rename_shift;reflexivity. Qed.
Lemma past_property B R S X T Q D : past (property B R S X T Q D)=before (property (shift_term B) (shift_term R) (shift_term S) (shift_term X) (shift_term T) (shift_term Q) (shift_term D)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Definition use_at G B R S X T Q D u n t j v z (HA:derives G (at_code B R S X T Q D u))
 (HI:derives G (ArithmeticPullbackInput.inputs B R S X T n t j u v z)) : derives G (ArithmeticPullbackSyntax.result B Q D n t u v z j).
Proof.
 pose (a:=fun k=>match k with 4=>n|3=>t|2=>j|1=>v|_=>z end).
 assert (HB:forall k,k<5->derives G (Le (a k) (base B))).
 { intros [|[|[|[|[|k]]]]] HK;try lia;unfold a.
 - eapply transitive;[exact (ArithmeticPullbackInput.size_field G B R S X T n t j u v z 1 HI)|apply ArithmeticDigitBounds.extend_left].
 - eapply transitive;[exact (ArithmeticPullbackInput.step_field G B R S X T n t j u v z 2 HI)|apply extend_right].
 - eapply transitive;[exact (ArithmeticPullbackInput.field G B R S X T n t j u v z 2 HI)|apply extend_right].
 - eapply transitive;[exact (ArithmeticPullbackInput.field G B R S X T n t j u v z 1 HI)|apply extend_right].
 - eapply transitive;[exact (ArithmeticPullbackInput.field G B R S X T n t j u v z 0 HI)|apply extend_right]. }
 pose proof (assigned 5 G (base B) _ a HB HA) as H;rewrite point_subst,!assign_up in H.
 exact (imp_elim _ _ _ H HI).
Defined.
Definition prior_value G B R S X T Q D u a (HP:derives G (before (property B R S X T Q D) u))
 (HA:derives G (Le (Succ a) u)) : derives G (at_code B R S X T Q D a).
Proof. pose proof (use_row G _ u a HP HA) as H;rewrite property_inst in H;exact H. Defined.

End ArithmeticPullbackInduction.
