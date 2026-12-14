(** Bounded remaining-count induction with an actual prefix from a fixed source. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticDigitSubstitution
 ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax
 ArithmeticLocalAssignments ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHeadPathProgram.
From PTSrk.SelfConsistency Require Import ArithmeticNormalHistorySyntax ArithmeticNormalHistoryConstructors ArithmeticNormalStepProgram ArithmeticCallSyntax ArithmeticStructuralCallBounds ArithmeticAdditionCancellation ArithmeticDigitBounds.
From PTSrk.SelfConsistency Require Import ArithmeticHeadPathDataBounds ArithmeticTermTowerBounds ArithmeticWeakPruningBounds ArithmeticWeakPruningSyntax ArithmeticBoundedWeakRecovery ArithmeticStandardProgram ArithmeticStandardBounds ArithmeticStrongInduction ArithmeticStructuralCallBounds.
Module ArithmeticHeadRecoverySyntax.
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
Import ArithmeticStrongInduction.ArithmeticStrongInduction.
Definition seed n t j:=Add n (Add t j).
Definition data n t j:=ArithmeticTermTowerBounds.iterate ArithmeticHeadPathDataBounds.fixed_height (seed n t j).
Definition head_limit A J:=Add (ArithmeticWeakPruningBounds.data A) (ArithmeticHeadPathProgram.query A A J A).
Lemma seed_rename n t j rho : rename_term rho (seed n t j)=seed (rename_term rho n) (rename_term rho t) (rename_term rho j).
Proof. reflexivity. Qed.
Lemma seed_subst n t j sigma : subst_term sigma (seed n t j)=seed (subst_term sigma n) (subst_term sigma t) (subst_term sigma j).
Proof. reflexivity. Qed.
Lemma data_rename n t j rho : rename_term rho (data n t j)=data (rename_term rho n) (rename_term rho t) (rename_term rho j).
Proof. unfold data;rewrite ArithmeticTermTowerBounds.iterate_rename,seed_rename;reflexivity. Qed.
Lemma data_subst n t j sigma : subst_term sigma (data n t j)=data (subst_term sigma n) (subst_term sigma t) (subst_term sigma j).
Proof. unfold data;rewrite ArithmeticTermTowerBounds.iterate_subst,seed_subst;reflexivity. Qed.
Lemma head_limit_rename A J rho : rename_term rho (head_limit A J)=head_limit (rename_term rho A) (rename_term rho J).
Proof. unfold head_limit,ArithmeticHeadPathProgram.query;cbn [rename_term];rewrite ArithmeticWeakPruningBounds.data_rename,invoke_rename;reflexivity. Qed.
Lemma head_limit_subst A J sigma : subst_term sigma (head_limit A J)=head_limit (subst_term sigma A) (subst_term sigma J).
Proof. unfold head_limit,ArithmeticHeadPathProgram.query;cbn [subst_term];rewrite ArithmeticWeakPruningBounds.data_subst,invoke_subst;reflexivity. Qed.
Definition n_seed G n t j : derives G (Le n (seed n t j)).
Proof. apply extend_right. Defined.
Definition t_seed G n t j : derives G (Le t (seed n t j)).
Proof. eapply transitive;[apply extend_right|apply extend_left]. Defined.
Definition j_seed G n t j : derives G (Le j (seed n t j)).
Proof. eapply transitive;apply extend_left. Defined.
Definition n_data G n t j : derives G (Le n (data n t j)).
Proof. eapply transitive;[apply n_seed|apply ArithmeticTermTowerBounds.increasing]. Defined.
Definition t_data G n t j : derives G (Le t (data n t j)).
Proof. eapply transitive;[apply t_seed|apply ArithmeticTermTowerBounds.increasing]. Defined.
Definition head_cover G A J V n t j u (HC:derives G (Le (head_limit A J) V))
 (HN:derives G (Le n A)) (HT:derives G (Le t A)) (HJ:derives G (Le j J)) (HU:derives G (Le u A)) :
 derives G (Le (ArithmeticHeadPathProgram.query n t j u) V).
Proof.
 eapply transitive;[|eapply transitive;[apply extend_left|exact HC]].
 apply ArithmeticStructuralCallBounds.pair_monotone;[apply reflexive|].
 apply ArithmeticStructuralCallBounds.pair_monotone;[exact HN|].
 apply ArithmeticStructuralCallBounds.pair_monotone;[exact HT|].
 apply ArithmeticStructuralCallBounds.pair_monotone;[exact HJ|].
 apply ArithmeticStructuralCallBounds.pair_monotone;[exact HU|apply reflexive].
Defined.
Definition certificate_cover G A J V w (HC:derives G (Le (head_limit A J) V))
 (HW:derives G (Le w (ArithmeticWeakPruningBounds.data A))) : derives G (Le w V).
Proof. eapply transitive;[exact HW|eapply transitive;[apply extend_right|exact HC]]. Defined.
Definition point P H V D n root u J i s k:=
 Imp (ArithmeticHeadPathProgram.fact P H n s i u)
 (Imp (ArithmeticHeadPathProgram.fact P H n root k s)
 (Imp (Le (Add k i) J) (ArithmeticHeadPathProgram.fact V D n s i u))).
Definition at_code P H V D n root u J i:=ArithmeticBoundedQuantifierBlocks.alls 2 P
 (point (up 2 P) (up 2 H) (up 2 V) (up 2 D) (up 2 n) (up 2 root) (up 2 u) (up 2 J) (up 2 i) (Var 1) (Var 0)).
Definition property P H V D n root u J:=at_code (shift_term P) (shift_term H) (shift_term V) (shift_term D) (shift_term n) (shift_term root) (shift_term u) (shift_term J) (Var 0).
Lemma point_bounded P H V D n root u J i s k : bounded (point P H V D n root u J i s k).
Proof. repeat apply bounded_imp;try apply ArithmeticHeadPathProgram.fact_bounded;constructor. Qed.
Lemma at_bounded P H V D n root u J i : bounded (at_code P H V D n root u J i).
Proof. apply alls_bounded,point_bounded. Qed.
Lemma point_rename P H V D n root u J i s k rho : rename_formula rho (point P H V D n root u J i s k)=
 point (rename_term rho P) (rename_term rho H) (rename_term rho V) (rename_term rho D) (rename_term rho n) (rename_term rho root) (rename_term rho u) (rename_term rho J) (rename_term rho i) (rename_term rho s) (rename_term rho k).
Proof. unfold point;cbn [rename_formula];rewrite !ArithmeticHeadPathProgram.fact_rename;reflexivity. Qed.
Lemma point_subst P H V D n root u J i s k sigma : subst_formula sigma (point P H V D n root u J i s k)=
 point (subst_term sigma P) (subst_term sigma H) (subst_term sigma V) (subst_term sigma D) (subst_term sigma n) (subst_term sigma root) (subst_term sigma u) (subst_term sigma J) (subst_term sigma i) (subst_term sigma s) (subst_term sigma k).
Proof. unfold point;cbn [subst_formula];rewrite !ArithmeticHeadPathProgram.fact_subst;reflexivity. Qed.
Lemma at_rename P H V D n root u J i rho : rename_formula rho (at_code P H V D n root u J i)=
 at_code (rename_term rho P) (rename_term rho H) (rename_term rho V) (rename_term rho D) (rename_term rho n) (rename_term rho root) (rename_term rho u) (rename_term rho J) (rename_term rho i).
Proof. unfold at_code;rewrite all_block_rename,point_rename,!up_rename;reflexivity. Qed.
Lemma at_subst P H V D n root u J i sigma : subst_formula sigma (at_code P H V D n root u J i)=
 at_code (subst_term sigma P) (subst_term sigma H) (subst_term sigma V) (subst_term sigma D) (subst_term sigma n) (subst_term sigma root) (subst_term sigma u) (subst_term sigma J) (subst_term sigma i).
Proof. unfold at_code;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,!lifted_up;reflexivity. Qed.
Lemma property_inst P H V D n root u J i : inst i (property P H V D n root u J)=at_code P H V D n root u J i.
Proof. unfold property,inst;rewrite at_subst,!instantiate_shift_term;reflexivity. Qed.
Lemma property_rename P H V D n root u J rho : rename_formula (lift_rename rho) (property P H V D n root u J)=
 property (rename_term rho P) (rename_term rho H) (rename_term rho V) (rename_term rho D) (rename_term rho n) (rename_term rho root) (rename_term rho u) (rename_term rho J).
Proof. unfold property;rewrite at_rename,!rename_shift;reflexivity. Qed.
Lemma past_property P H V D n root u J : past (property P H V D n root u J)=
 before (property (shift_term P) (shift_term H) (shift_term V) (shift_term D) (shift_term n) (shift_term root) (shift_term u) (shift_term J)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Definition use_at G P H V D n root u J i s k (HA:derives G (at_code P H V D n root u J i))
 (HF:derives G (ArithmeticHeadPathProgram.fact P H n s i u))
 (HP:derives G (ArithmeticHeadPathProgram.fact P H n root k s))
 (HK:derives G (Le (Add k i) J)) : derives G (ArithmeticHeadPathProgram.fact V D n s i u).
Proof.
 pose (a:=fun z=>match z with 0=>k|_=>s end).
 assert (HB:forall z,z<2->derives G (Le (a z) P)).
 { intros [|[|z]] Hz;try lia;unfold a;apply reflects;
 [exact (field_bound G H (Succ P) Context [n;root;k;s] 2 HP)|
 exact (field_bound G H (Succ P) Context [n;root;k;s] 3 HP)]. }
 pose proof (assigned 2 G P _ a HB HA) as HX;rewrite point_subst,!assign_up in HX.
 exact (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ HX HF) HP) HK).
Defined.
Definition prior G P H V D n root u J i s k j
 (HA:derives G (before (property P H V D n root u J) j))
 (HJ:derives G (Le (Succ i) j))
 (HF:derives G (ArithmeticHeadPathProgram.fact P H n s i u))
 (HP:derives G (ArithmeticHeadPathProgram.fact P H n root k s))
 (HK:derives G (Le (Add k i) J)) : derives G (ArithmeticHeadPathProgram.fact V D n s i u).
Proof. pose proof (use_row G _ j i HA HJ) as HX;rewrite property_inst in HX;exact (use_at G P H V D n root u J i s k HX HF HP HK). Defined.
End ArithmeticHeadRecoverySyntax.
Print Assumptions ArithmeticHeadRecoverySyntax.use_at.
