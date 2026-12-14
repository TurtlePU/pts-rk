(** Bounded source-code induction for original insertion cancellation. Both graph facts are actual accepted facts; scopes and totality are unnecessary for this equality law. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.
Module ArithmeticShiftCancellationSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors .
Definition point W T t k w h u:=Imp (fact T (Succ W) Shift [k;t;h]) (Imp (fact T (Succ W) Substitute [k;w;h;u]) (Eq u t)).
Definition at_code W T t:=alls 4 W (point (up 4 W) (up 4 T) (up 4 t) (Var 3) (Var 2) (Var 1) (Var 0)).
Definition property W T:=at_code (shift_term W) (shift_term T) (Var 0).
Lemma point_bounded W T t k w h u : bounded (point W T t k w h u).
Proof. apply bounded_imp;[apply fact_bounded|apply bounded_imp;[apply fact_bounded|constructor]]. Qed.
Lemma at_bounded W T t : bounded (at_code W T t).
Proof. apply alls_bounded,point_bounded. Qed.
Lemma point_rename W T t k w h u f : rename_formula f (point W T t k w h u)=point (rename_term f W) (rename_term f T) (rename_term f t) (rename_term f k) (rename_term f w) (rename_term f h) (rename_term f u).
Proof. unfold point;cbn [rename_formula];rewrite !fact_rename;reflexivity. Qed.
Lemma point_subst W T t k w h u f : subst_formula f (point W T t k w h u)=point (subst_term f W) (subst_term f T) (subst_term f t) (subst_term f k) (subst_term f w) (subst_term f h) (subst_term f u).
Proof. unfold point;cbn [subst_formula];rewrite !fact_subst;reflexivity. Qed.
Lemma at_rename W T t f : rename_formula f (at_code W T t)=at_code (rename_term f W) (rename_term f T) (rename_term f t).
Proof. unfold at_code;rewrite all_block_rename,point_rename,!up_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma at_subst W T t f : subst_formula f (at_code W T t)=at_code (subst_term f W) (subst_term f T) (subst_term f t).
Proof. unfold at_code;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,!lifted_up;cbn [subst_term lifts lift_subst];reflexivity. Qed.
Lemma property_inst W T t : inst t (property W T)=at_code W T t.
Proof. unfold property,inst;rewrite at_subst,!instantiate_shift_term;reflexivity. Qed.
Lemma property_rename W T f : rename_formula (lift_rename f) (property W T)=property (rename_term f W) (rename_term f T).
Proof. unfold property;rewrite at_rename,!rename_shift;reflexivity. Qed.
Lemma past_property W T : past (property W T)=before (property (shift_term W) (shift_term T)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Definition prior_value G W T t a (HP:derives G (before (property W T) t)) (HA:derives G (Le (Succ a) t)) : derives G (at_code W T a).
Proof. pose proof (use_row G _ t a HP HA) as H;rewrite property_inst in H;exact H. Defined.
Definition use_at G W T t k w h u (HP:derives G (at_code W T t))
 (HF:derives G (fact T (Succ W) Shift [k;t;h])) (HU:derives G (fact T (Succ W) Substitute [k;w;h;u])) : derives G (Eq u t).
Proof.
 pose (f:=fun z=>match z with 0=>u|1=>h|2=>w|_=>k end).
 assert (HB:forall z,z<4->derives G (Le (f z) W)).
 { intros [|[|[|[|z]]]] Hz;try lia;unfold f;apply reflects;
 first [exact (field_bound G T (Succ W) Substitute [k;w;h;u] 3 HU)|exact (field_bound G T (Succ W) Shift [k;t;h] 2 HF)|exact (field_bound G T (Succ W) Substitute [k;w;h;u] 1 HU)|exact (field_bound G T (Succ W) Shift [k;t;h] 0 HF)]. }
 pose proof (assigned 4 G W _ f HB HP) as H;rewrite point_subst,!assign_up in H.
 exact (imp_elim _ _ _ (imp_elim _ _ _ H HF) HU). Defined.

End ArithmeticShiftCancellationSyntax.
