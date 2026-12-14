(** Reuse the literal digit-history representation for actual counted head paths. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticDigitSubstitution
 ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax
 ArithmeticLocalAssignments ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHeadPathProgram.
From PTSrk.SelfConsistency Require Import ArithmeticNormalHistorySyntax ArithmeticNormalHistoryConstructors ArithmeticNormalStepProgram ArithmeticCallSyntax ArithmeticStructuralCallBounds ArithmeticAdditionCancellation ArithmeticDigitBounds.
Module ArithmeticHeadPathHistorySyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution
 ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticPrefixRules.ArithmeticPrefixRules
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
 ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticUniversalBlocks.ArithmeticUniversalBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Import ArithmeticNormalHistorySyntax.ArithmeticNormalHistorySyntax
 ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticAdditionCancellation.ArithmeticAdditionCancellation
 ArithmeticDigitBounds.ArithmeticDigitBounds.
Definition limit P:=Add P (ArithmeticNormalStepProgram.query ArithmeticNormalStepProgram.Step [P;P;P]).
Lemma limit_rename P rho : rename_term rho (limit P)=limit (rename_term rho P).
Proof. unfold limit;cbn [rename_term];rewrite ArithmeticNormalStepProgram.query_rename;reflexivity. Qed.
Definition source_cover G P M (HC:derives G (Le (limit P) M)) : derives G (Le P M).
Proof. eapply transitive;[apply extend_right|exact HC]. Defined.
Definition head_cover G P M n t u (HC:derives G (Le (limit P) M))
 (HN:derives G (Le n P)) (HT:derives G (Le t P)) (HU:derives G (Le u P)) :
 derives G (Le (ArithmeticNormalStepProgram.query ArithmeticNormalStepProgram.Step [n;t;u]) M).
Proof.
 eapply transitive;[|eapply transitive;[apply extend_left|exact HC]].
 apply ArithmeticStructuralCallBounds.pair_monotone;[apply reflexive|].
 apply ArithmeticStructuralCallBounds.pair_monotone;[exact HN|].
 apply ArithmeticStructuralCallBounds.pair_monotone;[exact HT|].
 apply ArithmeticStructuralCallBounds.pair_monotone;[exact HU|apply reflexive].
Defined.
Definition point P H M Q j n t u:=Imp (ArithmeticHeadPathProgram.fact P H n t j u) (result M Q n t u j).
Definition at_code P H M Q j:=ArithmeticBoundedQuantifierBlocks.alls 3 P
 (point (up 3 P) (up 3 H) (up 3 M) (up 3 Q) (up 3 j) (Var 2) (Var 1) (Var 0)).
Definition property P H M Q:=at_code (shift_term P) (shift_term H) (shift_term M) (shift_term Q) (Var 0).
Lemma point_bounded P H M Q j n t u : bounded (point P H M Q j n t u).
Proof. apply bounded_imp;[apply ArithmeticHeadPathProgram.fact_bounded|apply result_bounded]. Qed.
Lemma at_bounded P H M Q j : bounded (at_code P H M Q j).
Proof. apply alls_bounded,point_bounded. Qed.
Lemma point_rename P H M Q j n t u rho : rename_formula rho (point P H M Q j n t u)=
 point (rename_term rho P) (rename_term rho H) (rename_term rho M) (rename_term rho Q) (rename_term rho j) (rename_term rho n) (rename_term rho t) (rename_term rho u).
Proof. unfold point;cbn [rename_formula];rewrite ArithmeticHeadPathProgram.fact_rename,result_rename;reflexivity. Qed.
Lemma at_rename P H M Q j rho : rename_formula rho (at_code P H M Q j)=
 at_code (rename_term rho P) (rename_term rho H) (rename_term rho M) (rename_term rho Q) (rename_term rho j).
Proof. unfold at_code;rewrite all_block_rename,point_rename,!up_rename;reflexivity. Qed.
Lemma point_subst P H M Q j n t u sigma : subst_formula sigma (point P H M Q j n t u)=
 point (subst_term sigma P) (subst_term sigma H) (subst_term sigma M) (subst_term sigma Q) (subst_term sigma j) (subst_term sigma n) (subst_term sigma t) (subst_term sigma u).
Proof. unfold point;cbn [subst_formula];rewrite ArithmeticHeadPathProgram.fact_subst,result_subst;reflexivity. Qed.
Lemma at_subst P H M Q j sigma : subst_formula sigma (at_code P H M Q j)=
 at_code (subst_term sigma P) (subst_term sigma H) (subst_term sigma M) (subst_term sigma Q) (subst_term sigma j).
Proof. unfold at_code;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,!lifted_up;reflexivity. Qed.
Lemma property_inst P H M Q j : inst j (property P H M Q)=at_code P H M Q j.
Proof. unfold property,inst;rewrite at_subst,!instantiate_shift_term;reflexivity. Qed.
Lemma property_rename P H M Q rho : rename_formula (lift_rename rho) (property P H M Q)=
 property (rename_term rho P) (rename_term rho H) (rename_term rho M) (rename_term rho Q).
Proof. unfold property;rewrite at_rename,!rename_shift;reflexivity. Qed.
Lemma past_property P H M Q : past (property P H M Q)=
 before (property (shift_term P) (shift_term H) (shift_term M) (shift_term Q)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Definition use_at G P H M Q j n t u (HA:derives G (at_code P H M Q j))
 (HF:derives G (ArithmeticHeadPathProgram.fact P H n t j u)) : derives G (result M Q n t u j).
Proof.
 pose (a:=fun z=>match z with 0=>u|1=>t|_=>n end).
 assert (HB:forall z,z<3->derives G (Le (a z) P)).
 { intros [|[|[|z]]] Hz;try lia;unfold a;apply reflects;
 [exact (field_bound G H (Succ P) Context [n;t;j;u] 3 HF)|
 exact (field_bound G H (Succ P) Context [n;t;j;u] 1 HF)|
 exact (field_bound G H (Succ P) Context [n;t;j;u] 0 HF)]. }
 pose proof (assigned 3 G P _ a HB HA) as DX;rewrite point_subst,!assign_up in DX.
 exact (imp_elim _ _ _ DX HF).
Defined.
Definition prior G P H M Q j i n t u (HP:derives G (before (property P H M Q) j))
 (HI:derives G (Le (Succ i) j)) (HF:derives G (ArithmeticHeadPathProgram.fact P H n t i u)) : derives G (result M Q n t u i).
Proof. pose proof (use_row G _ j i HP HI) as DX;rewrite property_inst in DX;exact (use_at G P H M Q i n t u DX HF). Defined.
Definition equal_n G M Q n t u j v (HE:derives G (Eq n v))
 (HH:derives G (result M Q n t u j)) : derives G (result M Q v t u j).
Proof. pose proof (eq_subst G n v (result (shift_term M) (shift_term Q) (Var 0) (shift_term t) (shift_term u) (shift_term j))) as DX;
 unfold inst in DX;rewrite !result_subst,!instantiate_shift_term in DX;cbn [subst_term replace_zero] in DX;exact (DX HE HH). Defined.
Definition equal_t G M Q n t u j v (HE:derives G (Eq t v))
 (HH:derives G (result M Q n t u j)) : derives G (result M Q n v u j).
Proof. pose proof (eq_subst G t v (result (shift_term M) (shift_term Q) (shift_term n) (Var 0) (shift_term u) (shift_term j))) as DX;
 unfold inst in DX;rewrite !result_subst,!instantiate_shift_term in DX;cbn [subst_term replace_zero] in DX;exact (DX HE HH). Defined.
Definition equal_u G M Q n t u j v (HE:derives G (Eq u v))
 (HH:derives G (result M Q n t u j)) : derives G (result M Q n t v j).
Proof. pose proof (eq_subst G u v (result (shift_term M) (shift_term Q) (shift_term n) (shift_term t) (Var 0) (shift_term j))) as DX;
 unfold inst in DX;rewrite !result_subst,!instantiate_shift_term in DX;cbn [subst_term replace_zero] in DX;exact (DX HE HH). Defined.
Definition equal_j G M Q n t u j v (HE:derives G (Eq j v))
 (HH:derives G (result M Q n t u j)) : derives G (result M Q n t u v).
Proof. pose proof (eq_subst G j v (result (shift_term M) (shift_term Q) (shift_term n) (shift_term t) (shift_term u) (Var 0))) as DX;
 unfold inst in DX;rewrite !result_subst,!instantiate_shift_term in DX;cbn [subst_term replace_zero] in DX;exact (DX HE HH). Defined.
End ArithmeticHeadPathHistorySyntax.
Print Assumptions ArithmeticHeadPathHistorySyntax.use_at.
