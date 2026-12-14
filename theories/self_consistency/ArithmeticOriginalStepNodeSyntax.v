(** Bounded quadratic node-count invariant for the literal original step graph. *)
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
From PTSrk.SelfConsistency Require Import ArithmeticShiftNodes.
From PTSrk.SelfConsistency Require Import ArithmeticBoundedTermNodes ArithmeticTermNodesPositive ArithmeticProductComparison ArithmeticReplacementNodeAssembly.
From PTSrk.SelfConsistency Require Import ArithmeticSubstitutionNodes ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticReadbackMassDegree.
From PTSrk.SelfConsistency Require Import ArithmeticSubstitutionNodesSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticOriginalStepProgram ArithmeticWeakTargetNodesSyntax.
Module ArithmeticOriginalStepNodeSyntax.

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

Import ArithmeticNormalizedProgram.ArithmeticNormalizedProgram.
Import ArithmeticWeakTargetNodesSyntax.ArithmeticWeakTargetNodesSyntax.
(** Reuse the actual counting graph, quadratic result and capacity from
 weak beta. Quantify over original steps; annotations and both children remain. *)
Definition step:=ArithmeticOriginalStepProgram.fact.
Lemma step_rename V T n t u f : rename_formula f (step V T n t u)=step (rename_term f V) (rename_term f T) (rename_term f n) (rename_term f t) (rename_term f u).
Proof. apply ArithmeticOriginalStepProgram.fact_rename. Qed.
Lemma step_subst V T n t u f : subst_formula f (step V T n t u)=step (subst_term f V) (subst_term f T) (subst_term f n) (subst_term f t) (subst_term f u).
Proof. apply ArithmeticOriginalStepProgram.fact_subst. Qed.
Definition point (W R V T C H K t n u s:term):=Imp (count C H t s)
 (Imp (step V T n t u) (Imp (Le (square s) K) (result C H s u))).
Definition at_code W R V T C H K t:=ArithmeticBoundedQuantifierBlocks.alls 3 (Add V C)
 (point (up 3 W) (up 3 R) (up 3 V) (up 3 T) (up 3 C) (up 3 H) (up 3 K) (up 3 t) (Var 2) (Var 1) (Var 0)).
Definition property W R V T C H K:=at_code (shift_term W) (shift_term R) (shift_term V) (shift_term T) (shift_term C) (shift_term H) (shift_term K) (Var 0).
Lemma point_bounded W R V T C H K t n u s : bounded (point W R V T C H K t n u s).
Proof. apply bounded_imp;[apply ArithmeticTermNodesProgram.fact_bounded|apply bounded_imp;[apply ArithmeticOriginalStepProgram.fact_bounded|apply bounded_imp;[constructor|apply ArithmeticBoundedTermNodes.entry_bounded]]]. Qed.
Lemma at_bounded W R V T C H K t : bounded (at_code W R V T C H K t).
Proof. apply alls_bounded,point_bounded. Qed.
Lemma point_rename W R V T C H K t n u s f : rename_formula f (point W R V T C H K t n u s)=point (rename_term f W) (rename_term f R) (rename_term f V) (rename_term f T) (rename_term f C) (rename_term f H) (rename_term f K) (rename_term f t) (rename_term f n) (rename_term f u) (rename_term f s).
Proof. unfold point,count;cbn [rename_formula];rewrite ArithmeticTermNodesProgram.fact_rename,step_rename,result_rename;reflexivity. Qed.
Lemma at_rename W R V T C H K t f : rename_formula f (at_code W R V T C H K t)=at_code (rename_term f W) (rename_term f R) (rename_term f V) (rename_term f T) (rename_term f C) (rename_term f H) (rename_term f K) (rename_term f t).
Proof. unfold at_code;rewrite all_block_rename,point_rename,!up_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma point_subst W R V T C H K t n u s f : subst_formula f (point W R V T C H K t n u s)=point (subst_term f W) (subst_term f R) (subst_term f V) (subst_term f T) (subst_term f C) (subst_term f H) (subst_term f K) (subst_term f t) (subst_term f n) (subst_term f u) (subst_term f s).
Proof. unfold point,count;cbn [subst_formula];rewrite ArithmeticTermNodesProgram.fact_subst,step_subst,result_subst;reflexivity. Qed.
Lemma at_subst W R V T C H K t f : subst_formula f (at_code W R V T C H K t)=at_code (subst_term f W) (subst_term f R) (subst_term f V) (subst_term f T) (subst_term f C) (subst_term f H) (subst_term f K) (subst_term f t).
Proof. unfold at_code;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,!lifted_up;cbn [subst_term lifts lift_subst];reflexivity. Qed.
Lemma property_inst W R V T C H K t : inst t (property W R V T C H K)=at_code W R V T C H K t.
Proof. unfold property,inst;rewrite at_subst,!instantiate_shift_term;reflexivity. Qed.
Lemma property_rename W R V T C H K f : rename_formula (lift_rename f) (property W R V T C H K)=
 property (rename_term f W) (rename_term f R) (rename_term f V) (rename_term f T) (rename_term f C) (rename_term f H) (rename_term f K).
Proof. unfold property;rewrite at_rename,!rename_shift;reflexivity. Qed.
Lemma past_property W R V T C H K : past (property W R V T C H K)=
 before (property (shift_term W) (shift_term R) (shift_term V) (shift_term T) (shift_term C) (shift_term H) (shift_term K)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Definition use_at G W R V T C H K t n u s (HA:derives G (at_code W R V T C H K t))
 (HT:derives G (count C H t s)) (HF:derives G (step V T n t u)) (HK:derives G (Le (square s) K)) : derives G (result C H s u).
Proof.
 pose (f:=fun z=>match z with 0=>s|1=>u|_=>n end).
 assert (BW:forall z,z<3->derives G (Le (f z) (Add V C))).
 { intros [|[|[|z]]] Hz;try lia;unfold f.
 - eapply transitive;[apply reflects;exact (field_bound G H (Succ C) Context [t;s] 1 HT)|apply extend_left].
 - eapply transitive;[apply reflects;exact (field_bound G T (Succ V) Context [n;t;u] 2 HF)|apply extend_right].
 - eapply transitive;[apply reflects;exact (field_bound G T (Succ V) Context [n;t;u] 0 HF)|apply extend_right]. }
 pose proof (assigned 3 G (Add V C) _ f BW HA) as D;rewrite point_subst,!assign_up in D.
 exact (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ D HT) HF) HK).
Defined.
Definition prior G W R V T C H K t a n u s
 (HP:derives G (before (property W R V T C H K) t)) (HL:derives G (Le (Succ a) t))
 (HT:derives G (count C H a s)) (HF:derives G (step V T n a u)) (HK:derives G (Le (square s) K)) : derives G (result C H s u).
Proof. pose proof (use_row G _ t a HP HL) as D;rewrite property_inst in D;exact (use_at G W R V T C H K a n u s D HT HF HK). Defined.
End ArithmeticOriginalStepNodeSyntax.
Print Assumptions ArithmeticOriginalStepNodeSyntax.use_at.
