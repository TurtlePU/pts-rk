(** Bounded count induction for insertion through a counted head path.
    Both endpoint insertions use the ORIGINAL Shift table. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticDiscreteOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticFormulaActions ArithmeticDigitSubstitution
 ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedQuantifierBlocks
 ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticReadbackShiftSetup ArithmeticHeadPathProgram.
Module ArithmeticHeadPathShiftSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
 ArithmeticAdditionCancellation.ArithmeticAdditionCancellation
 ArithmeticDigitBounds.ArithmeticDigitBounds
 ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticDigitSubstitution.ArithmeticDigitSubstitution
 ArithmeticInductionSyntax.ArithmeticInductionSyntax
 ArithmeticPrefixRules.ArithmeticPrefixRules
 ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticClauseRenaming.ArithmeticClauseRenaming
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax
 ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
 ArithmeticLocalAssignments.ArithmeticLocalAssignments
 ArithmeticUniversalBlocks.ArithmeticUniversalBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticReadbackShiftSetup.ArithmeticReadbackShiftSetup.
Definition point P V H W K j n k t u a b:=Imp (Le k n)
 (Imp (ArithmeticHeadPathProgram.fact V H n t j u)
 (Imp (fact (shift_table P) (Succ (shift_bound P)) Shift [k;t;a])
 (Imp (fact (shift_table P) (Succ (shift_bound P)) Shift [k;u;b])
 (ArithmeticHeadPathProgram.fact W K (Succ n) a j b)))).
Definition at_code P V H W K j:=alls 6 (Add V (shift_bound P))
 (point (up_parameters 6 P) (up 6 V) (up 6 H) (up 6 W) (up 6 K) (up 6 j) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)).
Definition property P V H W K:=at_code (rename_parameters Datatypes.S P) (shift_term V) (shift_term H) (shift_term W) (shift_term K) (Var 0).
Lemma point_bounded P V H W K j n k t u a b : bounded (point P V H W K j n k t u a b).
Proof. unfold point;repeat first [apply bounded_imp|apply ArithmeticHeadPathProgram.fact_bounded|apply fact_bounded|constructor]. Qed.
Lemma at_bounded P V H W K j : bounded (at_code P V H W K j).
Proof. apply alls_bounded,point_bounded. Qed.
Lemma point_rename P V H W K j n k t u a b f : rename_formula f (point P V H W K j n k t u a b)=point (rename_parameters f P) (rename_term f V) (rename_term f H) (rename_term f W) (rename_term f K) (rename_term f j) (rename_term f n) (rename_term f k) (rename_term f t) (rename_term f u) (rename_term f a) (rename_term f b).
Proof. unfold point;cbn [rename_formula rename_term];rewrite !ArithmeticHeadPathProgram.fact_rename,!fact_rename;reflexivity. Qed.
Lemma point_subst P V H W K j n k t u a b f : subst_formula f (point P V H W K j n k t u a b)=point (subst_parameters f P) (subst_term f V) (subst_term f H) (subst_term f W) (subst_term f K) (subst_term f j) (subst_term f n) (subst_term f k) (subst_term f t) (subst_term f u) (subst_term f a) (subst_term f b).
Proof. unfold point;cbn [subst_formula subst_term];rewrite !ArithmeticHeadPathProgram.fact_subst,!fact_subst;reflexivity. Qed.
Lemma at_rename P V H W K j f : rename_formula f (at_code P V H W K j)=at_code (rename_parameters f P) (rename_term f V) (rename_term f H) (rename_term f W) (rename_term f K) (rename_term f j).
Proof. unfold at_code;rewrite all_block_rename,point_rename,up_parameters_rename,!up_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma at_subst P V H W K j f : subst_formula f (at_code P V H W K j)=at_code (subst_parameters f P) (subst_term f V) (subst_term f H) (subst_term f W) (subst_term f K) (subst_term f j).
Proof. unfold at_code;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,up_parameters_subst,!lifted_up;cbn [subst_term lifts lift_subst];reflexivity. Qed.
Lemma property_inst P V H W K j : inst j (property P V H W K)=at_code P V H W K j.
Proof. unfold property,inst;rewrite at_subst,parameters_inst,!instantiate_shift_term;reflexivity. Qed.
Lemma property_rename P V H W K f : rename_formula (lift_rename f) (property P V H W K)=
 property (rename_parameters f P) (rename_term f V) (rename_term f H) (rename_term f W) (rename_term f K).
Proof. unfold property;rewrite at_rename,parameters_shift,!rename_shift;reflexivity. Qed.
Lemma past_property P V H W K : past (property P V H W K)=
 before (property (rename_parameters Datatypes.S P) (shift_term V) (shift_term H) (shift_term W) (shift_term K)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Definition source_field G V H n t j u z (HF:derives G (ArithmeticHeadPathProgram.fact V H n t j u)) :
 derives G (Le (nth z [n;t;j;u] Zero) V).
Proof. apply reflects;exact (field_bound G H (Succ V) Context [n;t;j;u] z HF). Defined.
Definition shift_field G P k t a z (HF:derives G (fact (shift_table P) (Succ (shift_bound P)) Shift [k;t;a])) :
 derives G (Le (nth z [k;t;a] Zero) (shift_bound P)).
Proof. apply reflects;exact (field_bound G (shift_table P) (Succ (shift_bound P)) Shift [k;t;a] z HF). Defined.
Definition use_at G P V H W K j n k t u a b (HA:derives G (at_code P V H W K j))
 (HK:derives G (Le k n)) (HP:derives G (ArithmeticHeadPathProgram.fact V H n t j u))
 (HI:derives G (fact (shift_table P) (Succ (shift_bound P)) Shift [k;t;a]))
 (HO:derives G (fact (shift_table P) (Succ (shift_bound P)) Shift [k;u;b])) :
 derives G (ArithmeticHeadPathProgram.fact W K (Succ n) a j b).
Proof.
 pose (f:=fun z=>match z with 0=>b|1=>a|2=>u|3=>t|4=>k|_=>n end).
 assert (HB:forall z,z<6->derives G (Le (f z) (Add V (shift_bound P)))).
 { intros [|[|[|[|[|[|z]]]]]] Hz;try lia;unfold f.
   - eapply transitive;[exact (shift_field G P k u b 2 HO)|apply ArithmeticDigitBounds.extend_left].
   - eapply transitive;[exact (shift_field G P k t a 2 HI)|apply ArithmeticDigitBounds.extend_left].
   - eapply transitive;[exact (source_field G V H n t j u 3 HP)|apply extend_right].
   - eapply transitive;[exact (source_field G V H n t j u 1 HP)|apply extend_right].
   - eapply transitive;[exact HK|eapply transitive;[exact (source_field G V H n t j u 0 HP)|apply extend_right]].
   - eapply transitive;[exact (source_field G V H n t j u 0 HP)|apply extend_right]. }
 pose proof (assigned 6 G (Add V (shift_bound P)) _ f HB HA) as D;rewrite point_subst,parameters_assign,!assign_up in D.
 exact (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ D HK) HP) HI) HO).
Defined.
Definition prior_value G P V H W K j i (HP:derives G (before (property P V H W K) j)) (HI:derives G (Le (Succ i) j)) :
 derives G (at_code P V H W K i).
Proof. pose proof (use_row G _ j i HP HI) as D;rewrite property_inst in D;exact D. Defined.
End ArithmeticHeadPathShiftSyntax.
Print Assumptions ArithmeticHeadPathShiftSyntax.use_at.
