(** One bounded count-induction motive for path append and standard prepend.
    The two conclusions have the same literal four-field query; their actual
    least models distinguish the path and standard meanings. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticDiscreteOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticFormulaActions ArithmeticDigitSubstitution
 ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments
 ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHeadPathProgram ArithmeticStandardProgram.
Module ArithmeticHeadPathCompositionSyntax.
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
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax
 ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
 ArithmeticLocalAssignments.ArithmeticLocalAssignments
 ArithmeticUniversalBlocks.ArithmeticUniversalBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Definition point N V H W S j n t u k v:=Imp (ArithmeticHeadPathProgram.fact V H n t j u)
 (Imp (ArithmeticStandardProgram.fact W S n u k v) (Imp (Le (Add j k) N) (Imp (Le v N)
 (ArithmeticStandardProgram.fact W S n t (Add j k) v)))).
Definition at_code N V H W S j:=alls 5 (Add V W)
 (point (up 5 N) (up 5 V) (up 5 H) (up 5 W) (up 5 S) (up 5 j) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)).
Definition property N V H W S:=at_code (shift_term N) (shift_term V) (shift_term H) (shift_term W) (shift_term S) (Var 0).
Lemma point_bounded N V H W S j n t u k v : bounded (point N V H W S j n t u k v).
Proof. apply bounded_imp;[apply ArithmeticHeadPathProgram.fact_bounded|apply bounded_imp;
 [apply ArithmeticStandardProgram.fact_bounded|apply bounded_imp;[constructor|apply bounded_imp;
 [constructor|apply ArithmeticStandardProgram.fact_bounded]]]]. Qed.
Lemma at_bounded N V H W S j : bounded (at_code N V H W S j).
Proof. apply alls_bounded,point_bounded. Qed.
Lemma point_rename N V H W S j n t u k v f : rename_formula f (point N V H W S j n t u k v)=point (rename_term f N) (rename_term f V) (rename_term f H) (rename_term f W) (rename_term f S) (rename_term f j) (rename_term f n) (rename_term f t) (rename_term f u) (rename_term f k) (rename_term f v).
Proof. unfold point;cbn [rename_formula rename_term];rewrite ArithmeticHeadPathProgram.fact_rename,!ArithmeticStandardProgram.fact_rename;reflexivity. Qed.
Lemma point_subst N V H W S j n t u k v f : subst_formula f (point N V H W S j n t u k v)=point (subst_term f N) (subst_term f V) (subst_term f H) (subst_term f W) (subst_term f S) (subst_term f j) (subst_term f n) (subst_term f t) (subst_term f u) (subst_term f k) (subst_term f v).
Proof. unfold point;cbn [subst_formula subst_term];rewrite ArithmeticHeadPathProgram.fact_subst,!ArithmeticStandardProgram.fact_subst;reflexivity. Qed.
Lemma at_rename N V H W S j f : rename_formula f (at_code N V H W S j)=at_code (rename_term f N) (rename_term f V) (rename_term f H) (rename_term f W) (rename_term f S) (rename_term f j).
Proof. unfold at_code;rewrite all_block_rename,point_rename,!up_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma at_subst N V H W S j f : subst_formula f (at_code N V H W S j)=at_code (subst_term f N) (subst_term f V) (subst_term f H) (subst_term f W) (subst_term f S) (subst_term f j).
Proof. unfold at_code;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,!lifted_up;cbn [subst_term lifts lift_subst];reflexivity. Qed.
Lemma property_inst N V H W S j : inst j (property N V H W S)=at_code N V H W S j.
Proof. unfold property,inst;rewrite at_subst,!instantiate_shift_term;reflexivity. Qed.
Lemma property_rename N V H W S f : rename_formula (lift_rename f) (property N V H W S)=
 property (rename_term f N) (rename_term f V) (rename_term f H) (rename_term f W) (rename_term f S).
Proof. unfold property;rewrite at_rename,!rename_shift;reflexivity. Qed.
Lemma past_property N V H W S : past (property N V H W S)=
 before (property (shift_term N) (shift_term V) (shift_term H) (shift_term W) (shift_term S)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Definition use_at G N V H W S j n t u k v (HA:derives G (at_code N V H W S j))
 (HP:derives G (ArithmeticHeadPathProgram.fact V H n t j u))
 (HF:derives G (ArithmeticStandardProgram.fact W S n u k v))
 (BC:derives G (Le (Add j k) N)) (BV:derives G (Le v N)) :
 derives G (ArithmeticStandardProgram.fact W S n t (Add j k) v).
Proof.
 pose (a:=fun z=>match z with 0=>v|1=>k|2=>u|3=>t|_=>n end).
 assert (HB:forall z,z<5->derives G (Le (a z) (Add V W))).
 { intros [|[|[|[|[|z]]]]] Hz;try lia;unfold a.
   - eapply transitive;[apply reflects;exact (field_bound G S (Succ W) Context [n;u;k;v] 3 HF)|apply ArithmeticDigitBounds.extend_left].
   - eapply transitive;[apply reflects;exact (field_bound G S (Succ W) Context [n;u;k;v] 2 HF)|apply ArithmeticDigitBounds.extend_left].
   - eapply transitive;[apply reflects;exact (field_bound G H (Succ V) Context [n;t;j;u] 3 HP)|apply extend_right].
   - eapply transitive;[apply reflects;exact (field_bound G H (Succ V) Context [n;t;j;u] 1 HP)|apply extend_right].
   - eapply transitive;[apply reflects;exact (field_bound G H (Succ V) Context [n;t;j;u] 0 HP)|apply extend_right]. }
 pose proof (assigned 5 G (Add V W) _ a HB HA) as K;rewrite point_subst,!assign_up in K.
 exact (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ K HP) HF) BC) BV).
Defined.
Definition prior_value G N V H W S j i (HP:derives G (before (property N V H W S) j))
 (HI:derives G (Le (Succ i) j)) : derives G (at_code N V H W S i).
Proof. pose proof (use_row G _ j i HP HI) as K;rewrite property_inst in K;exact K. Defined.
End ArithmeticHeadPathCompositionSyntax.
Print Assumptions ArithmeticHeadPathCompositionSyntax.use_at.
