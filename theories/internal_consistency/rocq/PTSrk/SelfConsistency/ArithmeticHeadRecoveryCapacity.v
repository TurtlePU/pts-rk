(** A syntax-computed constant-height allowance covers all fixed destination carriers. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticDigitSubstitution
 ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax
 ArithmeticLocalAssignments ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHeadPathProgram.
From PTSrk.SelfConsistency Require Import ArithmeticNormalHistorySyntax ArithmeticNormalHistoryConstructors ArithmeticNormalStepProgram ArithmeticCallSyntax ArithmeticStructuralCallBounds ArithmeticAdditionCancellation ArithmeticDigitBounds.
From PTSrk.SelfConsistency Require Import ArithmeticHeadPathDataBounds ArithmeticTermTowerBounds ArithmeticWeakPruningBounds ArithmeticWeakPruningSyntax ArithmeticBoundedWeakRecovery ArithmeticStandardProgram ArithmeticStandardBounds ArithmeticStrongInduction ArithmeticStructuralCallBounds.
From PTSrk.SelfConsistency Require Import ArithmeticHeadRecoverySyntax ArithmeticFixedHeadRecovery ArithmeticNormalizedFacts.
Module ArithmeticHeadRecoveryCapacity.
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
Import ArithmeticHeadRecoverySyntax.ArithmeticHeadRecoverySyntax.
Definition limit n t j:=Add
 (ArithmeticBoundedWeakRecovery.original_bound (data n t j))
 (Add (ArithmeticBoundedWeakRecovery.normal_bound (data n t j)) (head_limit (data n t j) j)).
Lemma limit_rename n t j rho : rename_term rho (limit n t j)=limit (rename_term rho n) (rename_term rho t) (rename_term rho j).
Proof. unfold limit;cbn [rename_term];rewrite ArithmeticBoundedWeakRecovery.original_bound_rename,ArithmeticBoundedWeakRecovery.normal_bound_rename,head_limit_rename,!data_rename;reflexivity. Qed.
Lemma limit_subst n t j sigma : subst_term sigma (limit n t j)=limit (subst_term sigma n) (subst_term sigma t) (subst_term sigma j).
Proof. unfold limit;cbn [subst_term];rewrite ArithmeticBoundedWeakRecovery.original_bound_subst,ArithmeticBoundedWeakRecovery.normal_bound_subst,head_limit_subst,!data_subst;reflexivity. Qed.
Definition fixed_height:=ArithmeticTermTowerBounds.height (limit (Var 0) (Var 1) (Var 2)).
Definition tower_bound G A n t j (HN:derives G (Le n A)) (HT:derives G (Le t A)) (HJ:derives G (Le j A)) :
 derives G (Le (limit n t j) (ArithmeticTermTowerBounds.iterate fixed_height A)).
Proof.
 pose (s:=fun z=>match z with 0=>n|1=>t|_=>j end).
 assert (HB:forall z,derives G (Le (s z) A)) by (intros [|[|z]];assumption).
 pose proof (ArithmeticTermTowerBounds.expression_bound (limit (Var 0) (Var 1) (Var 2)) G s A HB) as HH.
 rewrite limit_subst in HH;exact HH.
Defined.
Definition original_cover G n t j C (HC:derives G (Le (limit n t j) C)) :
 derives G (Le (ArithmeticBoundedWeakRecovery.original_bound (data n t j)) C).
Proof. eapply transitive;[apply extend_right|exact HC]. Defined.
Definition normal_cover G n t j C (HC:derives G (Le (limit n t j) C)) :
 derives G (Le (ArithmeticBoundedWeakRecovery.normal_bound (data n t j)) C).
Proof. eapply transitive;[apply extend_right|eapply transitive;[apply extend_left|exact HC]]. Defined.
Definition path_cover G n t j C (HC:derives G (Le (limit n t j) C)) :
 derives G (Le (head_limit (data n t j) j) C).
Proof. eapply transitive;[apply extend_left|eapply transitive;[apply extend_left|exact HC]]. Defined.
Definition recover G B R N T P H C U Q D n t j u
 (MR:derives G (model B R (Succ B)))
 (MN:derives G (ArithmeticNormalizedFacts.model N R (Succ B) T (Succ N)))
 (MH:derives G (ArithmeticHeadPathProgram.model P T (Succ N) H))
 (MU:derives G (model C U (Succ C)))
 (MQ:derives G (ArithmeticNormalizedFacts.model C U (Succ C) Q (Succ C)))
 (MD:derives G (ArithmeticHeadPathProgram.model C Q (Succ C) D))
 (HC:derives G (Le (limit n t j) C))
 (HS:derives G (fact R (Succ B) Scope [n;t]))
 (HF:derives G (ArithmeticHeadPathProgram.fact P H n t j u)) :
 derives G (ArithmeticHeadPathProgram.fact C D n t j u).
Proof. eapply ArithmeticFixedHeadRecovery.fixed;
 [exact MR|exact MN|exact MH|exact MU|exact MQ|exact MD|eapply original_cover;exact HC|
 eapply normal_cover;exact HC|eapply path_cover;exact HC|exact HS|exact HF]. Defined.
End ArithmeticHeadRecoveryCapacity.
Eval vm_compute in ArithmeticHeadRecoveryCapacity.fixed_height.
Print Assumptions ArithmeticHeadRecoveryCapacity.tower_bound.
Print Assumptions ArithmeticHeadRecoveryCapacity.recover.
