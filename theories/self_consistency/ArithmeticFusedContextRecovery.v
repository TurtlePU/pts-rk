(** Reconstruct an accepted Context judgment from its two literal fields
    in a polynomial-size original checker carrier. Context extensions retain
    the same data allowance throughout the bounded induction. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticPrefixRules
  ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax
  ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts
  ArithmeticNumericEnvelopes ArithmeticNaturalHeadRecovery ArithmeticScopeCarrier.
From PTSrk.SelfConsistency Require Import ArithmeticDomainDeductions ArithmeticStrongInduction ArithmeticDigitBounds ArithmeticAdditionCancellation ArithmeticSuccessorDeductions ArithmeticPairDeductions ArithmeticCallSyntax ArithmeticCallBounds ArithmeticCallCongruence ArithmeticHornProofs ArithmeticHornCases ArithmeticClauseArguments ArithmeticBinaryConstructors ArithmeticScopeConstructors ArithmeticScopeClauseViews ArithmeticStructuralCallBounds ArithmeticQuantifierBlocks.
From PTSrk.SelfConsistency Require Import ArithmeticContextConstructors ArithmeticScopePolynomialRecovery
 ArithmeticFactTransport StructuralCodes.
Module ArithmeticFusedContextRecovery.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax
  ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax
  ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments
  ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes.

Import ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallCongruence.ArithmeticCallCongruence ArithmeticHornProofs.ArithmeticHornProofs ArithmeticHornCases.ArithmeticHornCases ArithmeticClauseArguments.ArithmeticClauseArguments ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticScopeConstructors.ArithmeticScopeConstructors ArithmeticScopeClauseViews.ArithmeticScopeClauseViews ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks.

Import StructuralCodes.
Definition capacity D:=Add D (ArithmeticScopePolynomialRecovery.capacity (ArithmeticScopeCarrier.scope_limit D)).
Lemma capacity_rename D f : rename_term f (capacity D)=capacity (rename_term f D).
Proof. unfold capacity;cbn [rename_term];rewrite ArithmeticScopePolynomialRecovery.capacity_rename,
 ArithmeticScopeCarrier.scope_limit_rename;reflexivity. Qed.
Lemma capacity_subst D f : subst_term f (capacity D)=capacity (subst_term f D).
Proof. unfold capacity;cbn [subst_term];rewrite ArithmeticScopePolynomialRecovery.capacity_subst,
 ArithmeticScopeCarrier.scope_limit_subst;reflexivity. Qed.
Definition data_cover G D W (H:derives G (Le (capacity D) W)) : derives G (Le D W).
Proof. eapply transitive;[apply extend_right|exact H]. Defined.
Definition point B R W T D t n:=Imp (fact R (Succ B) Context [n;t])
 (Imp (Le (invoke Context [n;t]) D) (fact T (Succ W) Context [n;t])).
Definition at_code B R W T D t:=ArithmeticBoundedQuantifierBlocks.alls 1 B
 (point (up 1 B) (up 1 R) (up 1 W) (up 1 T) (up 1 D) (up 1 t) (Var 0)).
Definition property B R W T D:=at_code (shift_term B) (shift_term R) (shift_term W) (shift_term T) (shift_term D) (Var 0).
Lemma at_bounded B R W T D t : bounded (at_code B R W T D t).
Proof. apply alls_bounded,bounded_imp;[apply fact_bounded|apply bounded_imp;[constructor|apply fact_bounded]]. Qed.
Lemma point_rename B R W T D t n f : rename_formula f (point B R W T D t n)=point (rename_term f B) (rename_term f R) (rename_term f W) (rename_term f T) (rename_term f D) (rename_term f t) (rename_term f n).
Proof. unfold point;cbn [rename_formula];rewrite !fact_rename,invoke_rename;reflexivity. Qed.
Lemma at_rename B R W T D t f : rename_formula f (at_code B R W T D t)=at_code (rename_term f B) (rename_term f R) (rename_term f W) (rename_term f T) (rename_term f D) (rename_term f t).
Proof. unfold at_code;rewrite all_block_rename,point_rename,!up_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma point_subst B R W T D t n f : subst_formula f (point B R W T D t n)=point (subst_term f B) (subst_term f R) (subst_term f W) (subst_term f T) (subst_term f D) (subst_term f t) (subst_term f n).
Proof. unfold point;cbn [subst_formula];rewrite !fact_subst,invoke_subst;reflexivity. Qed.
Lemma at_subst B R W T D t f : subst_formula f (at_code B R W T D t)=at_code (subst_term f B) (subst_term f R) (subst_term f W) (subst_term f T) (subst_term f D) (subst_term f t).
Proof. unfold at_code;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,!lifted_up;cbn [subst_term lifts lift_subst];reflexivity. Qed.
Lemma property_inst B R W T D t : inst t (property B R W T D)=at_code B R W T D t.
Proof. unfold property,inst;rewrite at_subst,!instantiate_shift_term;reflexivity. Qed.
Lemma property_rename B R W T D f : rename_formula (lift_rename f) (property B R W T D)=property (rename_term f B) (rename_term f R) (rename_term f W) (rename_term f T) (rename_term f D).
Proof. unfold property;rewrite at_rename,!rename_shift;reflexivity. Qed.
Lemma past_property B R W T D : past (property B R W T D)=before (property (shift_term B) (shift_term R) (shift_term W) (shift_term T) (shift_term D)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Definition use_at G B R W T D t n (HP:derives G (at_code B R W T D t))
 (HF:derives G (fact R (Succ B) Context [n;t])) (HB:derives G (Le (invoke Context [n;t]) D)) :
 derives G (fact T (Succ W) Context [n;t]).
Proof.
 assert (HN:forall z,z<1->derives G (Le ((fun _=>n) z) B)) by
 (intros z Hz;apply reflects;exact (field_bound G R (Succ B) Context [n;t] 0 HF)).
 pose proof (assigned 1 G B _ (fun _=>n) HN HP) as H;rewrite point_subst,!assign_up in H.
 exact (imp_elim _ _ _ (imp_elim _ _ _ H HF) HB).
Defined.
Definition prior_value G B R W T D t a (HP:derives G (before (property B R W T D) t))
 (HA:derives G (Le (Succ a) t)) : derives G (at_code B R W T D a).
Proof. pose proof (use_row G _ t a HP HA) as H;rewrite property_inst in H;exact H. Defined.
Definition query_equal G D n m a t (HN:derives G (Eq n m)) (HT:derives G (Eq a t))
 (HB:derives G (Le (invoke Context [m;t]) D)) : derives G (Le (invoke Context [n;a]) D).
Proof. eapply left_equality;[apply symmetry;apply call_two_equal;[exact HN|exact HT]|exact HB]. Defined.

Definition empty_step G B R W T D n t
 (MT:derives G (model W T (Succ W))) (HC:derives G (Le (capacity D) W))
 (HB:derives G (Le (invoke Context [n;t]) D)) :
 branch context_empty G B R (Succ B) (invoke Context [n;t]) (fact T (Succ W) Context [n;t]).
Proof.
 unfold branch;rewrite raise_zero.
 match goal with |-derives ?C _=>
 pose proof (argument C context_empty R (Succ B) Context [Zero;atom GEmpty] [n;t] 0 eq_refl (here _ _)) as EN;
 pose proof (argument C context_empty R (Succ B) Context [Zero;atom GEmpty] [n;t] 1 eq_refl (here _ _)) as ET end.
 cbn [nth] in EN,ET;unfold up in EN,ET;rewrite term_identity in EN,ET.
 eapply two_equal;[exact EN|exact ET|].
 eapply ArithmeticContextConstructors.empty;[apply under;exact MT|].
 eapply transitive;[eapply query_equal;[exact EN|exact ET|apply under;exact HB]|apply data_cover;apply under;exact HC].
Defined.
Definition extension_step G B R W T D n t
 (MR:derives G (model B R (Succ B))) (MT:derives G (model W T (Succ W)))
 (HC:derives G (Le (capacity D) W))
 (HP:derives G (before (property B R W T D) t))
 (HB:derives G (Le (invoke Context [n;t]) D)) :
 branch context_extend G B R (Succ B) (invoke Context [n;t]) (fact T (Succ W) Context [n;t]).
Proof.
 pose proof (push 3 B G _ MR) as PR;unfold raise in PR;rewrite model_rename in PR.
 pose proof (push 3 B G _ MT) as PT;unfold raise in PT;rewrite model_rename in PT.
 pose proof (push 3 B G _ HC) as PC;unfold raise in PC;cbn [rename_formula] in PC;rewrite capacity_rename in PC.
 pose proof (push 3 B G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 pose proof (push 3 B G _ HB) as PB;unfold raise in PB;cbn [rename_formula] in PB;rewrite invoke_rename in PB;cbn [map] in PB.
 unfold branch,raise;rewrite fact_rename;cbn [map].
 match goal with |-derives ?C _=>
 pose proof (argument C context_extend R (Succ B) Context [Succ (Var 0);binary GExtend (Var 1) (Var 2)] [n;t] 0 eq_refl (here _ _)) as EN;
 pose proof (argument C context_extend R (Succ B) Context [Succ (Var 0);binary GExtend (Var 1) (Var 2)] [n;t] 1 eq_refl (here _ _)) as ED;
 pose proof (premise C context_extend R (Succ B) (invoke Context [n;t]) 0 Context [Var 0;Var 1] ltac:(cbn;lia) eq_refl (here _ _)) as HC0;
 pose proof (premise C context_extend R (Succ B) (invoke Context [n;t]) 1 Scope [Var 0;Var 2] ltac:(cbn;lia) eq_refl (here _ _)) as HA0 end.
 cbn [nth] in EN,ED.
 match goal with |-derives ?C _=>
 assert (HR:derives C (Le (invoke Context [Succ (Var 0);binary GExtend (Var 1) (Var 2)]) (up 3 D))) by
 (eapply query_equal;[exact EN|exact ED|relax PB]) end.
 eapply two_equal;[exact EN|exact ED|].
 eapply ArithmeticContextConstructors.extension;[relax PT| | |eapply transitive;[exact HR|apply data_cover;relax PC]].
 - eapply use_at;[eapply prior_value;[relax PP|eapply right_equality;[exact ED|apply first_bound]]|exact HC0|].
   eapply transitive;[apply ArithmeticContextConstructors.parent_bound|exact HR].
 - eapply (ArithmeticScopePolynomialRecovery.from_fields _ (up 3 B) (up 3 R) (up 3 W) (up 3 T) (up 3 D));
   [relax PR|relax PT|eapply transitive;[apply extend_left|relax PC]|exact HA0| |].
   + eapply transitive;[apply successor_right,reflexive|].
     eapply transitive;[exact (call_field _ Context [Succ (Var 0);binary GExtend (Var 1) (Var 2)] 0)|exact HR].
   + eapply transitive;[apply forget_successor,second_bound|].
     eapply transitive;[exact (call_field _ Context [Succ (Var 0);binary GExtend (Var 1) (Var 2)] 1)|exact HR].
Defined.
Definition point_step G B R W T D n t
 (MR:derives G (model B R (Succ B))) (MT:derives G (model W T (Succ W)))
 (HC:derives G (Le (capacity D) W)) (HP:derives G (before (property B R W T D) t))
 (HF:derives G (fact R (Succ B) Context [n;t])) (HB:derives G (Le (invoke Context [n;t]) D)) :
 derives G (fact T (Succ W) Context [n;t]).
Proof.
 eapply checker;[|exact MR|eapply and_left;exact HF|eapply and_right;exact HF].
 change (branches [context_empty;context_extend] G B R (Succ B) (invoke Context [n;t]) (fact T (Succ W) Context [n;t])).
 split;[exact (empty_step G B R W T D n t MT HC HB)|].
 split;[exact (extension_step G B R W T D n t MR MT HC HP HB)|exact tt].
Defined.
Definition at_step G B R W T D t
 (MR:derives G (model B R (Succ B))) (MT:derives G (model W T (Succ W)))
 (HC:derives G (Le (capacity D) W)) (HP:derives G (before (property B R W T D) t)) : derives G (at_code B R W T D t).
Proof.
 pose proof (push 1 B G _ MR) as PR;unfold raise in PR;rewrite model_rename in PR.
 pose proof (push 1 B G _ MT) as PT;unfold raise in PT;rewrite model_rename in PT.
 pose proof (push 1 B G _ HC) as PC;unfold raise in PC;cbn [rename_formula] in PC;rewrite capacity_rename in PC.
 pose proof (push 1 B G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 apply ArithmeticBoundedQuantifierBlocks.introduce;do 2 apply imp_intro.
 eapply point_step;[relax PR|relax PT|relax PC|relax PP|apply under,here|apply here].
Defined.
Definition all_recover G B R W T D
 (MR:derives G (model B R (Succ B))) (MT:derives G (model W T (Succ W)))
 (HC:derives G (Le (capacity D) W)) : derives G (All (property B R W T D)).
Proof.
 apply course_of_values;[apply at_bounded|].
 pose proof (renaming _ _ Datatypes.S MR) as PR;rewrite model_rename in PR.
 pose proof (renaming _ _ Datatypes.S MT) as PT;rewrite model_rename in PT.
 pose proof (renaming _ _ Datatypes.S HC) as PC;cbn [rename_formula] in PC;rewrite capacity_rename in PC.
 apply all_intro,imp_intro;eapply at_step;[relax PR|relax PT|relax PC|].
 match goal with |-derives ?G _=>refine (eq_rect _ (fun A=>derives G A) _ _ (past_property B R W T D)) end;apply here.
Defined.
Definition recover G B R W T D n t
 (MR:derives G (model B R (Succ B))) (MT:derives G (model W T (Succ W)))
 (HC:derives G (Le (capacity D) W))
 (HF:derives G (fact R (Succ B) Context [n;t])) (HB:derives G (Le (invoke Context [n;t]) D)) :
 derives G (fact T (Succ W) Context [n;t]).
Proof.
 pose proof (all_elim G _ t (all_recover G B R W T D MR MT HC)) as H;rewrite property_inst in H.
 exact (use_at G B R W T D t n H HF HB).
Defined.
End ArithmeticFusedContextRecovery.
Print Assumptions ArithmeticFusedContextRecovery.recover.
