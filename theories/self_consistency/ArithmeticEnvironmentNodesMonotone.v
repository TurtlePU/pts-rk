(** Construction and inversion of bounded structural counts in environments. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder
 ArithmeticSuccessorDeductions ArithmeticFormulaActions ArithmeticDigitSubstitution
 ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticCallSyntax ArithmeticCallBounds
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticTermNodesProgram ArithmeticTermNodesBounds
 ArithmeticTermNodesViews ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticUniversalBlocks ArithmeticGroundHornSyntax ArithmeticLocalAssignments
 ArithmeticBinaryConstructors ArithmeticPairDeductions ArithmeticCallCongruence ArithmeticStructuralCallBounds ArithmeticClauseFormula ArithmeticBoundedClauseSyntax ArithmeticClauseRenaming.
From PTSrk.SelfConsistency Require Import ArithmeticDigitBounds ArithmeticAdditionCancellation.
From PTSrk.SelfConsistency Require Import StructuralCodes ArithmeticDomainDeductions ArithmeticHornProofs ArithmeticStrongInduction ArithmeticCheckerInversion ArithmeticHornCases ArithmeticClauseArguments ArithmeticScopeConstructors ArithmeticShiftNodesSyntax ArithmeticBinaryConstructors.
From PTSrk.SelfConsistency Require Import ArithmeticTreeCodes ArithmeticTreeDeductions ArithmeticFactTransport ArithmeticHornInstanceSyntax ArithmeticClauseInvariant ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticRelativeHornConstruction ArithmeticEnvironmentNodesProgram ArithmeticBoundedTermNodes.
From PTSrk.SelfConsistency Require Import ArithmeticEnvironmentNodes.
Module ArithmeticEnvironmentNodesMonotone.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
 ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticInductionSyntax.ArithmeticInductionSyntax
 ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCallBounds.ArithmeticCallBounds
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
 ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticClauseRenaming.ArithmeticClauseRenaming.
Import ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticAdditionCancellation.ArithmeticAdditionCancellation.
Import StructuralCodes ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticHornProofs.ArithmeticHornProofs ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticCheckerInversion.ArithmeticCheckerInversion ArithmeticHornCases.ArithmeticHornCases ArithmeticClauseArguments.ArithmeticClauseArguments ArithmeticScopeConstructors.ArithmeticScopeConstructors ArithmeticShiftNodesSyntax.ArithmeticShiftNodesSyntax ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.

Import ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticTreeDeductions.ArithmeticTreeDeductions ArithmeticFactTransport.ArithmeticFactTransport ArithmeticHornInstanceSyntax.ArithmeticHornInstanceSyntax ArithmeticClauseInvariant.ArithmeticClauseInvariant ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticRelativeHornConstruction.ArithmeticRelativeHornConstruction ArithmeticEnvironmentNodesProgram.ArithmeticEnvironmentNodesProgram.


Definition point Y A B D E:=Imp (fact Y A B E)
 (Imp (Le (query D E) Y) (fact Y A D E)).
Definition property Y A B D:=point (shift_term Y) (shift_term A) (shift_term B) (shift_term D) (Var 0).
Lemma point_bounded Y A B D E : bounded (point Y A B D E).
Proof. apply bounded_imp;[apply fact_bounded|apply bounded_imp;[constructor|apply fact_bounded]]. Qed.
Lemma point_rename Y A B D E rho : rename_formula rho (point Y A B D E)=
 point (rename_term rho Y) (rename_term rho A) (rename_term rho B) (rename_term rho D) (rename_term rho E).
Proof. unfold point;cbn [rename_formula];rewrite !fact_rename,query_rename;reflexivity. Qed.
Lemma point_subst Y A B D E rho : subst_formula rho (point Y A B D E)=
 point (subst_term rho Y) (subst_term rho A) (subst_term rho B) (subst_term rho D) (subst_term rho E).
Proof. unfold point;cbn [subst_formula];rewrite !fact_subst,query_subst;reflexivity. Qed.
Lemma property_rename Y A B D rho : rename_formula (lift_rename rho) (property Y A B D)=
 property (rename_term rho Y) (rename_term rho A) (rename_term rho B) (rename_term rho D).
Proof. unfold property;rewrite point_rename,!rename_shift;reflexivity. Qed.
Lemma property_inst Y A B D E : inst E (property Y A B D)=point Y A B D E.
Proof. unfold property,inst;rewrite point_subst,!instantiate_shift_term;reflexivity. Qed.
Lemma past_property Y A B D : past (property Y A B D)=before
 (property (shift_term Y) (shift_term A) (shift_term B) (shift_term D)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Definition prior G Y A B D E F (HP:derives G (before (property Y A B D) E))
 (HF:derives G (Le (Succ F) E)) (HL:derives G (fact Y A B F))
 (HB:derives G (Le (query D F) Y)) : derives G (fact Y A D F).
Proof.
 pose proof (use_row G _ E F HP HF) as K;rewrite property_inst in K.
 exact (imp_elim _ _ _ (imp_elim _ _ _ K HL) HB).
Defined.
Definition empty_branch G Y C H A B D E
 (HM:derives G (model Y C H A)) (HB:derives G (Le (query D E) Y)) :
 branch empty_rule G Y H (Succ C) A (Succ Y) (query B E) (fact Y A D E).
Proof.
 pose proof (push 1 Y G _ HM) as PM;unfold raise in PM;rewrite model_rename in PM.
 pose proof (push 1 Y G _ HB) as PB;unfold raise in PB;cbn [rename_formula] in PB;rewrite query_rename in PB.
 unfold branch,raise;rewrite fact_rename.
 match goal with |-derives ?K _=>pose proof (argument K empty_rule H (Succ C) A (Succ Y) Context [Var 0;atom GEmpty] [B;E] 1 eq_refl (here _ _)) as EE end.
 cbn [nth] in EE.
 eapply ArithmeticEnvironmentNodes.fact_equal;[exact EE|].
 eapply ArithmeticEnvironmentNodes.empty;[relax PM|].
 eapply left_equality;[eapply ArithmeticShiftNodesSyntax.query_equal;[apply eq_reflexivity|apply symmetry;exact EE]|relax PB].
Defined.
Definition extension_branch G Y C H A B D E
 (HM:derives G (model Y C H A)) (BD:derives G (Le B D))
 (HP:derives G (before (property Y A B D) E)) (HB:derives G (Le (query D E) Y)) :
 branch extension_rule G Y H (Succ C) A (Succ Y) (query B E) (fact Y A D E).
Proof.
 pose proof (push 4 Y G _ HM) as PM;unfold raise in PM;rewrite model_rename in PM.
 pose proof (push 4 Y G _ BD) as PD;unfold raise in PD;cbn [rename_formula] in PD.
 pose proof (push 4 Y G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 pose proof (push 4 Y G _ HB) as PB;unfold raise in PB;cbn [rename_formula] in PB;rewrite query_rename in PB.
 unfold branch,raise;rewrite fact_rename.
 match goal with |-derives ?K _=>
 pose proof (argument K extension_rule H (Succ C) A (Succ Y) Context [Var 0;binary GExtend (Var 1) (Var 2)] [B;E] 0 eq_refl (here _ _)) as EB;
 pose proof (argument K extension_rule H (Succ C) A (Succ Y) Context [Var 0;binary GExtend (Var 1) (Var 2)] [B;E] 1 eq_refl (here _ _)) as EE;
 pose proof (recursive_premise K extension_rule H (Succ C) A (Succ Y) (query B E) 0 Context [Var 0;Var 1] ltac:(cbn;lia) eq_refl (here _ _)) as HT;
 pose proof (external_premise K extension_rule H (Succ C) A (Succ Y) (query B E) 0 Context [Var 2;Var 3] ltac:(cbn;lia) eq_refl (here _ _)) as HC;
 pose proof (tests K extension_rule H (Succ C) A (Succ Y) (query B E) (here _ _)) as HG;
 assert (BQ:derives K (Le (query (up 4 D) (binary GExtend (Var 1) (Var 2))) (up 4 Y))) by
 (eapply left_equality;[eapply ArithmeticShiftNodesSyntax.query_equal;[apply eq_reflexivity|apply symmetry;exact EE]|relax PB]) end.
 cbn [nth] in EB,EE.
 eapply ArithmeticEnvironmentNodes.fact_equal;[exact EE|].
 eapply ArithmeticEnvironmentNodes.extension;[relax PM| |exact HC| |exact BQ].
 - eapply prior;[relax PP|eapply right_equality;[exact EE|apply first_bound]| |].
   + eapply ArithmeticEnvironmentNodes.bound_equal;[exact EB|exact HT].
   + eapply transitive;[apply ArithmeticShiftNodesSyntax.query_monotone;[apply reflexive|apply forget_successor,first_bound]|exact BQ].
 - eapply transitive;[eapply right_equality;[exact EB|eapply and_left;exact HG]|relax PD].
Defined.
Definition step G Y C H A B D E
 (HM:derives G (model Y C H A)) (BD:derives G (Le B D))
 (HP:derives G (before (property Y A B D) E)) : derives G (point Y A B D E).
Proof.
 apply imp_intro,imp_intro.
 eapply cases;[|relax HM|apply under,here].
 split;[eapply empty_branch;[relax HM|apply here]|].
 split;[eapply extension_branch;[relax HM|relax BD|relax HP|apply here]|exact tt].
Defined.
Definition all_monotone G Y C H A B D
 (HM:derives G (model Y C H A)) (BD:derives G (Le B D)) : derives G (All (property Y A B D)).
Proof.
 apply course_of_values;[apply point_bounded|].
 pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite model_rename in PM.
 pose proof (renaming _ _ Datatypes.S BD) as PD;cbn [rename_formula] in PD.
 apply all_intro,imp_intro;eapply step;[relax PM|relax PD|].
 match goal with |-derives ?K _=>refine (eq_rect _ (fun F=>derives K F) _ _ (past_property Y A B D)) end;apply here.
Defined.
Definition enlarge G Y C H A B D E
 (HM:derives G (model Y C H A)) (BD:derives G (Le B D))
 (HF:derives G (fact Y A B E)) (HB:derives G (Le (query D E) Y)) : derives G (fact Y A D E).
Proof.
 pose proof (all_elim G _ E (all_monotone G Y C H A B D HM BD)) as K;rewrite property_inst in K.
 exact (imp_elim _ _ _ (imp_elim _ _ _ K HF) HB).
Defined.
End ArithmeticEnvironmentNodesMonotone.
Print Assumptions ArithmeticEnvironmentNodesMonotone.enlarge.
