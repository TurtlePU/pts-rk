(** Every accepted node count is bounded by the original annotated term code. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticPrefixRules
  ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax
  ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts
  ArithmeticNumericEnvelopes ArithmeticNaturalModelRecovery ArithmeticScopeCarrier.
From PTSrk.SelfConsistency Require Import ArithmeticDomainDeductions ArithmeticStrongInduction ArithmeticDigitBounds ArithmeticAdditionCancellation ArithmeticSuccessorDeductions ArithmeticPairDeductions ArithmeticCallSyntax ArithmeticCallBounds ArithmeticCallCongruence ArithmeticHornProofs ArithmeticHornCases ArithmeticClauseArguments ArithmeticBinaryConstructors ArithmeticScopeConstructors ArithmeticScopeClauseViews ArithmeticStructuralCallBounds ArithmeticQuantifierBlocks.
From PTSrk.SelfConsistency Require Import ArithmeticTermNodesProgram ArithmeticTermNodesBounds ArithmeticTermNodesViews ArithmeticShiftNodesSyntax ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.
From PTSrk.SelfConsistency Require Import ArithmeticAdditionOrder.
Module ArithmeticTermNodesCodeBound.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax
  ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax
  ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments
  ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes.

Import ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallCongruence.ArithmeticCallCongruence ArithmeticHornProofs.ArithmeticHornProofs ArithmeticHornCases.ArithmeticHornCases ArithmeticClauseArguments.ArithmeticClauseArguments ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticScopeConstructors.ArithmeticScopeConstructors ArithmeticScopeClauseViews.ArithmeticScopeClauseViews ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks.

Import ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticTermNodesProgram.ArithmeticTermNodesProgram.
Definition point B R t s:=Imp (fact B R t s) (Le s t).
Definition at_code B R t:=ArithmeticBoundedQuantifierBlocks.alls 1 B (point (up 1 B) (up 1 R) (up 1 t) (Var 0)).
Definition property B R:=at_code (shift_term B) (shift_term R) (Var 0).
Lemma at_bounded B R t : bounded (at_code B R t).
Proof. apply alls_bounded,bounded_imp;[apply fact_bounded|constructor]. Qed.
Lemma point_rename B R t s rho : rename_formula rho (point B R t s)=point (rename_term rho B) (rename_term rho R) (rename_term rho t) (rename_term rho s).
Proof. unfold point;cbn [rename_formula];rewrite fact_rename;reflexivity. Qed.
Lemma point_subst B R t s sigma : subst_formula sigma (point B R t s)=point (subst_term sigma B) (subst_term sigma R) (subst_term sigma t) (subst_term sigma s).
Proof. unfold point;cbn [subst_formula];rewrite fact_subst;reflexivity. Qed.
Lemma at_rename B R t rho : rename_formula rho (at_code B R t)=at_code (rename_term rho B) (rename_term rho R) (rename_term rho t).
Proof. unfold at_code;rewrite all_block_rename,point_rename,!up_rename;reflexivity. Qed.
Lemma at_subst B R t sigma : subst_formula sigma (at_code B R t)=at_code (subst_term sigma B) (subst_term sigma R) (subst_term sigma t).
Proof. unfold at_code;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,!lifted_up;reflexivity. Qed.
Lemma property_inst B R t : inst t (property B R)=at_code B R t.
Proof. unfold property,inst;rewrite at_subst,!instantiate_shift_term;reflexivity. Qed.
Lemma property_rename B R rho : rename_formula (lift_rename rho) (property B R)=property (rename_term rho B) (rename_term rho R).
Proof. unfold property;rewrite at_rename,!rename_shift;reflexivity. Qed.
Lemma past_property B R : past (property B R)=before (property (shift_term B) (shift_term R)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Definition use_at G B R t s (HP:derives G (at_code B R t)) (HF:derives G (fact B R t s)) : derives G (Le s t).
Proof.
 assert (HS:forall z,z<1->derives G (Le ((fun _=>s) z) B)) by
 (intros z Hz;apply reflects;exact (field_bound G R (Succ B) Context [t;s] 1 HF)).
 pose proof (assigned 1 G B _ (fun _=>s) HS HP) as D;rewrite point_subst,!assign_up in D.
 exact (imp_elim _ _ _ D HF).
Defined.
Definition prior G B R t a s (HP:derives G (before (property B R) t))
 (HA:derives G (Le (Succ a) t)) (HF:derives G (fact B R a s)) : derives G (Le s a).
Proof. pose proof (use_row G _ t a HP HA) as D;rewrite property_inst in D;exact (use_at G B R a s D HF). Defined.
Definition leaf_step G variable B R t s : branch (leaf_rule variable) G B Zero Zero R (Succ B) (query t s) (Le s t).
Proof.
 unfold branch;rewrite ArithmeticTermNodesViews.leaf_size;unfold raise;cbn [rename_formula].
 match goal with |-derives ?C _=>
 pose proof (argument C (leaf_rule variable) Zero Zero R (Succ B) Context [unary (leaf_tag variable) (Var 0);Succ Zero] [t;s] 0 eq_refl (here _ _)) as ET;
 pose proof (argument C (leaf_rule variable) Zero Zero R (Succ B) Context [unary (leaf_tag variable) (Var 0);Succ Zero] [t;s] 1 eq_refl (here _ _)) as ES end.
 rewrite ArithmeticTermNodesViews.leaf_size in ET,ES;cbn [nth] in ET,ES.
 eapply left_equality;[exact ES|eapply right_equality;[exact ET|apply ArithmeticTermNodesBounds.leaf_positive]].
Defined.
Definition node_step G q B R t s (HP:derives G (before (property B R) t)) :
 branch (node_rule q) G B Zero Zero R (Succ B) (query t s) (Le s t).
Proof.
 pose proof (push 4 B G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 unfold branch;rewrite ArithmeticTermNodesViews.node_size;unfold raise;cbn [rename_formula].
 match goal with |-derives ?C _=>
 pose proof (argument C (node_rule q) Zero Zero R (Succ B) Context [binary (tag q) (Var 0) (Var 1);Succ (Add (Var 2) (Var 3))] [t;s] 0 eq_refl (here _ _)) as ET;
 pose proof (argument C (node_rule q) Zero Zero R (Succ B) Context [binary (tag q) (Var 0) (Var 1);Succ (Add (Var 2) (Var 3))] [t;s] 1 eq_refl (here _ _)) as ES;
 pose proof (recursive_premise C (node_rule q) Zero Zero R (Succ B) (query t s) 0 Context [Var 0;Var 2] ltac:(destruct q;cbn;lia) eq_refl (here _ _)) as FA;
 pose proof (recursive_premise C (node_rule q) Zero Zero R (Succ B) (query t s) 1 Context [Var 1;Var 3] ltac:(destruct q;cbn;lia) eq_refl (here _ _)) as FB end.
 rewrite ArithmeticTermNodesViews.node_size in ET,ES,FA,FB;cbn [nth] in ET,ES.
 eapply left_equality;[exact ES|eapply right_equality;[exact ET|]].
 eapply transitive;[apply successor_monotone,ArithmeticAdditionOrder.monotone|apply ArithmeticTermNodesBounds.binary_sum].
 - eapply prior;[relax PP|eapply right_equality;[exact ET|apply first_bound]|exact FA].
 - eapply prior;[relax PP|eapply right_equality;[exact ET|apply second_bound]|exact FB].
Defined.
Definition point_step G B R t s (MR:derives G (model B R))
 (HP:derives G (before (property B R) t)) (HF:derives G (fact B R t s)) : derives G (Le s t).
Proof. eapply cases;[|exact MR|exact HF].
 split;[apply leaf_step|];split;[apply leaf_step|];
 split;[apply node_step;exact HP|];split;[apply node_step;exact HP|];split;[apply node_step;exact HP|exact tt]. Defined.
Definition at_step G B R t (MR:derives G (model B R))
 (HP:derives G (before (property B R) t)) : derives G (at_code B R t).
Proof.
 pose proof (push 1 B G _ MR) as PR;unfold raise in PR;rewrite model_rename in PR.
 pose proof (push 1 B G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro.
 eapply point_step;[relax PR|relax PP|apply here].
Defined.
Definition all_bounded G B R (MR:derives G (model B R)) : derives G (All (property B R)).
Proof. apply course_of_values;[apply at_bounded|].
 pose proof (renaming _ _ Datatypes.S MR) as PR;rewrite model_rename in PR.
 apply all_intro,imp_intro;eapply at_step;[relax PR|].
 match goal with |-derives ?C _=>refine (eq_rect _ (fun A=>derives C A) _ _ (past_property B R)) end;apply here.
Defined.
Definition bound G B R t s (MR:derives G (model B R)) (HF:derives G (fact B R t s)) : derives G (Le s t).
Proof. pose proof (all_elim G _ t (all_bounded G B R MR)) as D;rewrite property_inst in D;exact (use_at G B R t s D HF). Defined.
Definition sentence:=ArithmeticQuantifierBlocks.alls 4
 (Imp (model (Var 3) (Var 2)) (Imp (fact (Var 3) (Var 2) (Var 1) (Var 0)) (Le (Var 0) (Var 1)))).
Definition closed : derives [] sentence.
Proof. unfold sentence;do 4 apply all_intro;do 2 apply imp_intro;eapply bound;[apply under,here|apply here]. Defined.
End ArithmeticTermNodesCodeBound.
Print Assumptions ArithmeticTermNodesCodeBound.closed.
Print Assumptions ArithmeticTermNodesCodeBound.bound.
