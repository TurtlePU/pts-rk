(** Bounded count induction for offset transport of original head paths, with explicit source scope in the zero-length case. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticHeadOffsetSetup ArithmeticHeadOffsetOperations ArithmeticHeadPathProgram.
Module ArithmeticHeadOffsetSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticHeadOffsetSetup.ArithmeticHeadOffsetSetup ArithmeticHeadOffsetOperations.ArithmeticHeadOffsetOperations.
Definition point P V H W K j n k e t u a b:=Imp (Le k n) (Imp (Le e (source_bound P)) (Imp (scoped P n t)
 (Imp (ArithmeticHeadPathProgram.fact V H n t j u)
 (Imp (shifted P k e t a) (Imp (shifted P k e u b) (ArithmeticHeadPathProgram.fact W K (Add n e) a j b)))))).
Definition at_code P V H W K j:=alls 7 (Add V (offset_bound P))
 (point (up_parameters 7 P) (up 7 V) (up 7 H) (up 7 W) (up 7 K) (up 7 j) (Var 6) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)).
Definition property P V H W K:=at_code (rename_parameters Datatypes.S P) (shift_term V) (shift_term H) (shift_term W) (shift_term K) (Var 0).
Lemma point_bounded P V H W K j n k e t u a b : bounded (point P V H W K j n k e t u a b).
Proof. unfold point;do 2 (apply bounded_imp;[constructor|]);apply bounded_imp;[apply scoped_bounded|apply bounded_imp;[apply ArithmeticHeadPathProgram.fact_bounded|apply bounded_imp;[apply fact_bounded|apply bounded_imp;[apply fact_bounded|apply ArithmeticHeadPathProgram.fact_bounded]]]]. Qed.
Lemma at_bounded P V H W K j : bounded (at_code P V H W K j).
Proof. apply alls_bounded,point_bounded. Qed.
Lemma point_rename P V H W K j n k e t u a b f : rename_formula f (point P V H W K j n k e t u a b)=point (rename_parameters f P) (rename_term f V) (rename_term f H) (rename_term f W) (rename_term f K) (rename_term f j) (rename_term f n) (rename_term f k) (rename_term f e) (rename_term f t) (rename_term f u) (rename_term f a) (rename_term f b).
Proof. unfold point;cbn [rename_formula];rewrite scoped_rename,!ArithmeticHeadPathProgram.fact_rename,!shifted_rename;reflexivity. Qed.
Lemma at_rename P V H W K j f : rename_formula f (at_code P V H W K j)=at_code (rename_parameters f P) (rename_term f V) (rename_term f H) (rename_term f W) (rename_term f K) (rename_term f j).
Proof. unfold at_code;rewrite all_block_rename,point_rename,up_parameters_rename,!up_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma point_subst P V H W K j n k e t u a b f : subst_formula f (point P V H W K j n k e t u a b)=point (subst_parameters f P) (subst_term f V) (subst_term f H) (subst_term f W) (subst_term f K) (subst_term f j) (subst_term f n) (subst_term f k) (subst_term f e) (subst_term f t) (subst_term f u) (subst_term f a) (subst_term f b).
Proof. unfold point;cbn [subst_formula];rewrite scoped_subst,!ArithmeticHeadPathProgram.fact_subst,!shifted_subst;reflexivity. Qed.
Lemma at_subst P V H W K j f : subst_formula f (at_code P V H W K j)=at_code (subst_parameters f P) (subst_term f V) (subst_term f H) (subst_term f W) (subst_term f K) (subst_term f j).
Proof. unfold at_code;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,up_parameters_subst,!lifted_up;cbn [subst_term lifts lift_subst];reflexivity. Qed.
Lemma property_inst P V H W K j : inst j (property P V H W K)=at_code P V H W K j.
Proof. unfold property,inst;rewrite at_subst,parameters_inst,!instantiate_shift_term;reflexivity. Qed.
Lemma property_rename P V H W K f : rename_formula (lift_rename f) (property P V H W K)=property (rename_parameters f P) (rename_term f V) (rename_term f H) (rename_term f W) (rename_term f K).
Proof. unfold property;rewrite at_rename,parameters_shift,!rename_shift;reflexivity. Qed.
Lemma past_property P V H W K : past (property P V H W K)=before (property (rename_parameters Datatypes.S P) (shift_term V) (shift_term H) (shift_term W) (shift_term K)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Definition source_field G V H n t j u z (HF:derives G (ArithmeticHeadPathProgram.fact V H n t j u)) : derives G (Le (nth z [n;t;j;u] Zero) V).
Proof. apply reflects;exact (field_bound G H (Succ V) Context [n;t;j;u] z HF). Defined.
Definition offset_field G P k e t a z (HF:derives G (shifted P k e t a)) : derives G (Le (nth z [k;e;t;a] Zero) (offset_bound P)).
Proof. apply reflects;exact (field_bound G (offset_table P) (Succ (offset_bound P)) Shift [k;e;t;a] z HF). Defined.
Definition use_at G P V H W K j n k e t u a b (HA:derives G (at_code P V H W K j)) (HK:derives G (Le k n))
 (HD:derives G (Le e (source_bound P))) (HS:derives G (scoped P n t)) (HP:derives G (ArithmeticHeadPathProgram.fact V H n t j u))
 (HI:derives G (shifted P k e t a)) (HO:derives G (shifted P k e u b)) : derives G (ArithmeticHeadPathProgram.fact W K (Add n e) a j b).
Proof.
 pose (f:=fun z=>match z with 0=>b|1=>a|2=>u|3=>t|4=>e|5=>k|_=>n end).
 assert (HB:forall z,z<7->derives G (Le (f z) (Add V (offset_bound P)))).
 { intros [|[|[|[|[|[|[|z]]]]]]] Hz;try lia;unfold f.
 - eapply transitive;[exact (offset_field G P k e u b 3 HO)|apply extend_left].
 - eapply transitive;[exact (offset_field G P k e t a 3 HI)|apply extend_left].
 - eapply transitive;[exact (source_field G V H n t j u 3 HP)|apply extend_right].
 - eapply transitive;[exact (source_field G V H n t j u 1 HP)|apply extend_right].
 - eapply transitive;[exact (offset_field G P k e t a 1 HI)|apply extend_left].
 - eapply transitive;[exact (offset_field G P k e t a 0 HI)|apply extend_left].
 - eapply transitive;[exact (source_field G V H n t j u 0 HP)|apply extend_right]. }
 pose proof (assigned 7 G (Add V (offset_bound P)) _ f HB HA) as D;rewrite point_subst,parameters_assign,!assign_up in D.
 exact (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ D HK) HD) HS) HP) HI) HO). Defined.
Definition prior_value G P V H W K j i (HP:derives G (before (property P V H W K) j)) (HI:derives G (Le (Succ i) j)) : derives G (at_code P V H W K i).
Proof. pose proof (use_row G _ j i HP HI) as D;rewrite property_inst in D;exact D. Defined.


End ArithmeticHeadOffsetSyntax.
