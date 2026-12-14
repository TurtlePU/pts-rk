(** Recover the exact accepted structural count in any least count model
    that covers its actual query. The target carrier is independent of the
    source carrier. Both annotated children decrease in code and count. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticPrefixRules
  ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax
  ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts
  ArithmeticNumericEnvelopes ArithmeticNaturalModelRecovery ArithmeticScopeCarrier.
From PTSrk.SelfConsistency Require Import ArithmeticDomainDeductions ArithmeticStrongInduction ArithmeticDigitBounds ArithmeticAdditionCancellation ArithmeticSuccessorDeductions ArithmeticPairDeductions ArithmeticCallSyntax ArithmeticCallBounds ArithmeticCallCongruence ArithmeticHornProofs ArithmeticHornCases ArithmeticClauseArguments ArithmeticBinaryConstructors ArithmeticScopeConstructors ArithmeticScopeClauseViews ArithmeticStructuralCallBounds ArithmeticQuantifierBlocks.
From PTSrk.SelfConsistency Require Import ArithmeticTermNodesProgram ArithmeticTermNodesBounds ArithmeticTermNodesViews ArithmeticShiftNodesSyntax ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.
Module ArithmeticTermNodesRecovery.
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
Lemma query_rename t s f : rename_term f (query t s)=query (rename_term f t) (rename_term f s).
Proof. unfold query;rewrite invoke_rename;reflexivity. Qed.
Lemma query_subst t s f : subst_term f (query t s)=query (subst_term f t) (subst_term f s).
Proof. unfold query;rewrite invoke_subst;reflexivity. Qed.
Definition point B R W T t s:=Imp (fact B R t s) (Imp (Le (query t s) W) (fact W T t s)).
Definition at_code B R W T t:=ArithmeticBoundedQuantifierBlocks.alls 1 B
 (point (up 1 B) (up 1 R) (up 1 W) (up 1 T) (up 1 t) (Var 0)).
Definition property B R W T:=at_code (shift_term B) (shift_term R) (shift_term W) (shift_term T) (Var 0).
Lemma at_bounded B R W T t : bounded (at_code B R W T t).
Proof. apply alls_bounded,bounded_imp;[apply fact_bounded|apply bounded_imp;[constructor|apply fact_bounded]]. Qed.
Lemma point_rename B R W T t s f : rename_formula f (point B R W T t s)=point (rename_term f B) (rename_term f R) (rename_term f W) (rename_term f T) (rename_term f t) (rename_term f s).
Proof. unfold point;cbn [rename_formula];rewrite !fact_rename,query_rename;reflexivity. Qed.
Lemma at_rename B R W T t f : rename_formula f (at_code B R W T t)=at_code (rename_term f B) (rename_term f R) (rename_term f W) (rename_term f T) (rename_term f t).
Proof. unfold at_code;rewrite all_block_rename,point_rename,!up_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma point_subst B R W T t s f : subst_formula f (point B R W T t s)=point (subst_term f B) (subst_term f R) (subst_term f W) (subst_term f T) (subst_term f t) (subst_term f s).
Proof. unfold point;cbn [subst_formula];rewrite !fact_subst,query_subst;reflexivity. Qed.
Lemma at_subst B R W T t f : subst_formula f (at_code B R W T t)=at_code (subst_term f B) (subst_term f R) (subst_term f W) (subst_term f T) (subst_term f t).
Proof. unfold at_code;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,!lifted_up;cbn [subst_term lifts lift_subst];reflexivity. Qed.
Lemma property_inst B R W T t : inst t (property B R W T)=at_code B R W T t.
Proof. unfold property,inst;rewrite at_subst,!instantiate_shift_term;reflexivity. Qed.
Lemma property_rename B R W T f : rename_formula (lift_rename f) (property B R W T)=property (rename_term f B) (rename_term f R) (rename_term f W) (rename_term f T).
Proof. unfold property;rewrite at_rename,!rename_shift;reflexivity. Qed.
Lemma past_property B R W T : past (property B R W T)=before (property (shift_term B) (shift_term R) (shift_term W) (shift_term T)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Definition use_at G B R W T t s (HP:derives G (at_code B R W T t))
 (HF:derives G (fact B R t s)) (HB:derives G (Le (query t s) W)) : derives G (fact W T t s).
Proof.
 assert (HS:forall z,z<1->derives G (Le ((fun _=>s) z) B)) by
 (intros z Hz;apply reflects;exact (field_bound G R (Succ B) Context [t;s] 1 HF)).
 pose proof (assigned 1 G B _ (fun _=>s) HS HP) as D;rewrite point_subst,!assign_up in D.
 exact (imp_elim _ _ _ (imp_elim _ _ _ D HF) HB).
Defined.
Definition prior G B R W T t a s (HP:derives G (before (property B R W T) t))
 (HA:derives G (Le (Succ a) t)) (HF:derives G (fact B R a s))
 (HB:derives G (Le (query a s) W)) : derives G (fact W T a s).
Proof. pose proof (use_row G _ t a HP HA) as D;rewrite property_inst in D;exact (use_at G B R W T a s D HF HB). Defined.
Definition head_equal G W a t i s (ET:derives G (Eq a t)) (ES:derives G (Eq i s))
 (HB:derives G (Le (query t s) W)) : derives G (Le (query a i) W).
Proof. eapply left_equality;[apply symmetry;exact (call_two_equal G Context a i t s ET ES)|exact HB]. Defined.
Definition leaf_step G variable B R W T t s
 (MT:derives G (model W T)) (HB:derives G (Le (query t s) W)) :
 branch (leaf_rule variable) G B Zero Zero R (Succ B) (query t s) (fact W T t s).
Proof.
 pose proof (push 1 B G _ MT) as PT;unfold raise in PT;rewrite model_rename in PT.
 pose proof (push 1 B G _ HB) as PB;unfold raise in PB;cbn [rename_formula] in PB;rewrite query_rename in PB.
 unfold branch;rewrite ArithmeticTermNodesViews.leaf_size;unfold raise;rewrite fact_rename.
 match goal with |-derives ?D _=>
 pose proof (argument D (leaf_rule variable) Zero Zero R (Succ B) Context [unary (leaf_tag variable) (Var 0);Succ Zero] [t;s] 0 eq_refl (here _ _)) as ET;
 pose proof (argument D (leaf_rule variable) Zero Zero R (Succ B) Context [unary (leaf_tag variable) (Var 0);Succ Zero] [t;s] 1 eq_refl (here _ _)) as ES end.
 rewrite ArithmeticTermNodesViews.leaf_size in ET,ES;cbn [nth] in ET,ES.
 eapply ArithmeticTermNodesBounds.transport;[exact ET|exact ES|].
 eapply leaf;[relax PT|eapply head_equal;[exact ET|exact ES|relax PB]].
Defined.
Definition node_step G q B R W T t s
 (MT:derives G (model W T))
 (HP:derives G (before (property B R W T) t)) (HB:derives G (Le (query t s) W)) :
 branch (node_rule q) G B Zero Zero R (Succ B) (query t s) (fact W T t s).
Proof.
 pose proof (push 4 B G _ MT) as PT;unfold raise in PT;rewrite model_rename in PT.
 pose proof (push 4 B G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 pose proof (push 4 B G _ HB) as PB;unfold raise in PB;cbn [rename_formula] in PB;rewrite query_rename in PB.
 unfold branch;rewrite ArithmeticTermNodesViews.node_size;unfold raise;rewrite fact_rename.
 match goal with |-derives ?D _=>
 pose proof (argument D (node_rule q) Zero Zero R (Succ B) Context [binary (tag q) (Var 0) (Var 1);Succ (Add (Var 2) (Var 3))] [t;s] 0 eq_refl (here _ _)) as ET;
 pose proof (argument D (node_rule q) Zero Zero R (Succ B) Context [binary (tag q) (Var 0) (Var 1);Succ (Add (Var 2) (Var 3))] [t;s] 1 eq_refl (here _ _)) as ES;
 pose proof (recursive_premise D (node_rule q) Zero Zero R (Succ B) (query t s) 0 Context [Var 0;Var 2] ltac:(destruct q;cbn;lia) eq_refl (here _ _)) as FA;
 pose proof (recursive_premise D (node_rule q) Zero Zero R (Succ B) (query t s) 1 Context [Var 1;Var 3] ltac:(destruct q;cbn;lia) eq_refl (here _ _)) as FB end.
 rewrite ArithmeticTermNodesViews.node_size in ET,ES,FA,FB;cbn [nth] in ET,ES.
 match goal with |-derives ?D _=>
 assert (BH:derives D (Le (query (binary (tag q) (Var 0) (Var 1)) (Succ (Add (Var 2) (Var 3)))) (up 4 W))) by
 (eapply head_equal;[exact ET|exact ES|relax PB]) end.
 eapply ArithmeticTermNodesBounds.transport;[exact ET|exact ES|].
 eapply node;[relax PT| | |exact BH].
 - eapply prior;[relax PP|eapply right_equality;[exact ET|apply first_bound]|exact FA|].
   eapply transitive;[apply ArithmeticShiftNodesSyntax.query_monotone;[apply forget_successor,first_bound|apply successor_right,extend_right]|exact BH].
 - eapply prior;[relax PP|eapply right_equality;[exact ET|apply second_bound]|exact FB|].
   eapply transitive;[apply ArithmeticShiftNodesSyntax.query_monotone;[apply forget_successor,second_bound|apply successor_right,extend_left]|exact BH].
Defined.
Definition point_step G B R W T t s
 (MR:derives G (model B R)) (MT:derives G (model W T))
 (HP:derives G (before (property B R W T) t))
 (HF:derives G (fact B R t s)) (HB:derives G (Le (query t s) W)) : derives G (fact W T t s).
Proof.
 eapply cases;[|exact MR|exact HF].
 split;[exact (leaf_step G false B R W T t s MT HB)|].
 split;[exact (leaf_step G true B R W T t s MT HB)|].
 split;[exact (node_step G PiNode B R W T t s MT HP HB)|].
 split;[exact (node_step G LamNode B R W T t s MT HP HB)|].
 split;[exact (node_step G AppNode B R W T t s MT HP HB)|exact tt].
Defined.
Definition at_step G B R W T t (MR:derives G (model B R)) (MT:derives G (model W T))
 (HP:derives G (before (property B R W T) t)) : derives G (at_code B R W T t).
Proof.
 pose proof (push 1 B G _ MR) as PR;unfold raise in PR;rewrite model_rename in PR.
 pose proof (push 1 B G _ MT) as PT;unfold raise in PT;rewrite model_rename in PT.
 pose proof (push 1 B G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 apply ArithmeticBoundedQuantifierBlocks.introduce;do 2 apply imp_intro.
 eapply point_step;[relax PR|relax PT|relax PP|apply under,here|apply here].
Defined.
Definition all_recover G B R W T (MR:derives G (model B R)) (MT:derives G (model W T)) : derives G (All (property B R W T)).
Proof.
 apply course_of_values;[apply at_bounded|].
 pose proof (renaming _ _ Datatypes.S MR) as PR;rewrite model_rename in PR.
 pose proof (renaming _ _ Datatypes.S MT) as PT;rewrite model_rename in PT.
 apply all_intro,imp_intro;eapply at_step;[relax PR|relax PT|].
 match goal with |-derives ?D _=>refine (eq_rect _ (fun A=>derives D A) _ _ (past_property B R W T)) end;apply here.
Defined.
Definition recover G B R W T t s (MR:derives G (model B R)) (MT:derives G (model W T))
 (HF:derives G (fact B R t s)) (HB:derives G (Le (query t s) W)) : derives G (fact W T t s).
Proof. pose proof (all_elim G _ t (all_recover G B R W T MR MT)) as D;rewrite property_inst in D;exact (use_at G B R W T t s D HF HB). Defined.
Definition from_fields G B R W T t s A K
 (MR:derives G (model B R)) (MT:derives G (model W T))
 (HF:derives G (fact B R t s)) (HQ:derives G (Le (query A K) W))
 (HT:derives G (Le t A)) (HS:derives G (Le s K)) : derives G (fact W T t s).
Proof. eapply recover;[exact MR|exact MT|exact HF|eapply transitive;[apply ArithmeticShiftNodesSyntax.query_monotone;[exact HT|exact HS]|exact HQ]]. Defined.
Definition sentence:=ArithmeticQuantifierBlocks.alls 4
 (Imp (model (Var 3) (Var 2)) (Imp (model (Var 1) (Var 0)) (All (property (Var 3) (Var 2) (Var 1) (Var 0))))).
Definition universal : derives [] sentence.
Proof. unfold sentence;do 4 apply all_intro;do 2 apply imp_intro;apply all_recover;[apply under,here|apply here]. Defined.
End ArithmeticTermNodesRecovery.
Print Assumptions ArithmeticTermNodesRecovery.recover.
Print Assumptions ArithmeticTermNodesRecovery.universal.
