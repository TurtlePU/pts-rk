(** A single bounded source-code induction for normal-order exclusion. Existing atomic-normal facts are promoted by a proved rule, avoiding a duplicated two-motive induction. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticNormalStepProgram ArithmeticNormalStepConstructors ArithmeticNormalizedFacts ArithmeticNormalizedProgram.
Module ArithmeticNormalStepExclusionSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors .

Definition point N V T U s n u:=Imp (ArithmeticNormalizedFacts.fact T (Succ N) ArithmeticNormalizedProgram.Normal [n;s])
 (Imp (ArithmeticNormalStepProgram.fact V U ArithmeticNormalStepProgram.Step [n;s;u]) Bot).
Definition at_code N V T U s:=alls 2 V (point (up 2 N) (up 2 V) (up 2 T) (up 2 U) (up 2 s) (Var 1) (Var 0)).
Definition property N V T U:=at_code (shift_term N) (shift_term V) (shift_term T) (shift_term U) (Var 0).
Lemma point_bounded N V T U s n u : bounded (point N V T U s n u).
Proof. apply bounded_imp;[apply ArithmeticNormalizedFacts.fact_bounded|apply bounded_imp;[apply ArithmeticNormalStepProgram.fact_bounded|constructor]]. Qed.
Lemma at_bounded N V T U s : bounded (at_code N V T U s).
Proof. apply alls_bounded,point_bounded. Qed.
Lemma point_rename N V T U s n u f : rename_formula f (point N V T U s n u)=point (rename_term f N) (rename_term f V) (rename_term f T) (rename_term f U) (rename_term f s) (rename_term f n) (rename_term f u).
Proof. unfold point;cbn [rename_formula];rewrite ArithmeticNormalizedFacts.fact_rename,ArithmeticNormalStepProgram.fact_rename;reflexivity. Qed.
Lemma point_subst N V T U s n u f : subst_formula f (point N V T U s n u)=point (subst_term f N) (subst_term f V) (subst_term f T) (subst_term f U) (subst_term f s) (subst_term f n) (subst_term f u).
Proof. unfold point;cbn [subst_formula];unfold ArithmeticNormalizedFacts.fact;rewrite ArithmeticCheckerFacts.fact_subst,ArithmeticNormalStepProgram.fact_subst;reflexivity. Qed.
Lemma at_rename N V T U s f : rename_formula f (at_code N V T U s)=at_code (rename_term f N) (rename_term f V) (rename_term f T) (rename_term f U) (rename_term f s).
Proof. unfold at_code;rewrite all_block_rename,point_rename,!up_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma at_subst N V T U s f : subst_formula f (at_code N V T U s)=at_code (subst_term f N) (subst_term f V) (subst_term f T) (subst_term f U) (subst_term f s).
Proof. unfold at_code;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,!lifted_up;cbn [subst_term lifts lift_subst];reflexivity. Qed.
Lemma property_inst N V T U s : inst s (property N V T U)=at_code N V T U s.
Proof. unfold property,inst;rewrite at_subst,!instantiate_shift_term;reflexivity. Qed.
Lemma property_rename N V T U f : rename_formula (lift_rename f) (property N V T U)=property (rename_term f N) (rename_term f V) (rename_term f T) (rename_term f U).
Proof. unfold property;rewrite at_rename,!rename_shift;reflexivity. Qed.
Lemma past_property N V T U : past (property N V T U)=before (property (shift_term N) (shift_term V) (shift_term T) (shift_term U)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Definition use_at G N V T U s n u (HA:derives G (at_code N V T U s))
 (HN:derives G (ArithmeticNormalizedFacts.fact T (Succ N) ArithmeticNormalizedProgram.Normal [n;s]))
 (HS:derives G (ArithmeticNormalStepProgram.fact V U ArithmeticNormalStepProgram.Step [n;s;u])) : derives G Bot.
Proof.
 pose (values:=fun z=>match z with 0=>u|_=>n end).
 assert (HB:forall z,z<2->derives G (Le (values z) V)).
 { intros [|[|z]] Hz;try lia;unfold values;
 first [exact (ArithmeticNormalStepConstructors.fact_field G V U ArithmeticNormalStepProgram.Step [n;s;u] 2 HS)|exact (ArithmeticNormalStepConstructors.fact_field G V U ArithmeticNormalStepProgram.Step [n;s;u] 0 HS)]. }
 pose proof (assigned 2 G V _ values HB HA) as H;rewrite point_subst,!assign_up in H.
 exact (imp_elim _ _ _ (imp_elim _ _ _ H HN) HS).
Defined.
Definition prior_value G N V T U s a (HP:derives G (before (property N V T U) s))
 (HA:derives G (Le (Succ a) s)) : derives G (at_code N V T U a).
Proof. pose proof (use_row G _ s a HP HA) as H;rewrite property_inst in H;exact H. Defined.

End ArithmeticNormalStepExclusionSyntax.
