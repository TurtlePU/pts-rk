(** Fixed-height elementary bounds on actual counted head paths. All carriers
+    are auxiliary; the data bound uses only context, source and count. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticDomainDeductions
 ArithmeticSuccessorDeductions ArithmeticFormulaActions ArithmeticDigitSubstitution
 ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticCallBounds ArithmeticCheckerProgram
 ArithmeticCheckerFacts ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticUniversalBlocks ArithmeticGroundHornSyntax ArithmeticLocalAssignments
 ArithmeticClauseFormula ArithmeticBoundedClauseSyntax ArithmeticClauseRenaming
 ArithmeticAdditionOrder ArithmeticDigitBounds ArithmeticAdditionCancellation
 ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution ArithmeticNormalHistorySyntax
 ArithmeticNormalStepProgram ArithmeticNormalNodeEnvelope ArithmeticQuadraticEnvelope
 ArithmeticBoundedTermNodes ArithmeticExponentLaws.
From PTSrk.SelfConsistency Require Import ArithmeticNormalHistoryNodeSyntax
 ArithmeticNormalHistoryTraversal ArithmeticNormalHistoryRows.
From PTSrk.SelfConsistency Require Import ArithmeticUniformNormalCodeStep ArithmeticNormalHistoryNodes ArithmeticPairEnvelope ArithmeticAffineIterationEnvelope.
From PTSrk.SelfConsistency Require Import ArithmeticNormalHistoryCodeSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticNormalHistoryCodes ArithmeticExponentLaws ArithmeticCallEnvelope.
From PTSrk.SelfConsistency Require Import ArithmeticSubstitutionCodeSetup ArithmeticScopeModelRecovery ArithmeticNumericEnvelopes ArithmeticWeakTargetNodesSyntax ArithmeticStructuralCallBounds.
From PTSrk.SelfConsistency Require Import ArithmeticTreeCodes ArithmeticCallSyntax ArithmeticTermNodesProgram ArithmeticNormalizedProgram ArithmeticUniformHistoryCeiling ArithmeticHeadPathHistory ArithmeticHeadPathHistorySyntax ArithmeticHeadPathProgram ArithmeticTermNodesTotality ArithmeticTermNodesSyntax ArithmeticTermNodesBounds ArithmeticModelCarrier ArithmeticRelativeModelCarrier ArithmeticPositiveMonotonicity ArithmeticNormalizedFacts ArithmeticOriginalModelExistence.
From PTSrk.SelfConsistency Require Import ArithmeticStandardBranchPotential ArithmeticStandardProgram ArithmeticStandardBounds ArithmeticHeadRecoveryCapacity ArithmeticTermTowerBounds ArithmeticStandardRecovery.
From PTSrk.SelfConsistency Require Import ArithmeticStandardDataBudget ArithmeticFixedStandardRecovery.
Module ArithmeticStandardRecoveryCapacity.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticInductionSyntax.ArithmeticInductionSyntax
 ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticCallBounds.ArithmeticCallBounds
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
 ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticClauseRenaming.ArithmeticClauseRenaming
 ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticAdditionCancellation.ArithmeticAdditionCancellation
 ArithmeticBoundedDigits.ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution.ArithmeticBoundedDigitSubstitution
 ArithmeticNormalHistorySyntax.ArithmeticNormalHistorySyntax ArithmeticNormalNodeEnvelope.ArithmeticNormalNodeEnvelope.
Import ArithmeticNormalHistoryNodeSyntax.ArithmeticNormalHistoryNodeSyntax.
Import ArithmeticUniformNormalCodeStep.ArithmeticUniformNormalCodeStep.
Import ArithmeticNormalHistoryCodeSyntax.ArithmeticNormalHistoryCodeSyntax.
Import ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticTreeCodes.ArithmeticTreeCodes.
Import ArithmeticStandardDataBudget.ArithmeticStandardDataBudget.
Definition limit n t j:=Add (destination_bound n t j) (standard_bound n t j).
Lemma limit_rename n t j rho : rename_term rho (limit n t j)=limit (rename_term rho n) (rename_term rho t) (rename_term rho j).
Proof. unfold limit;cbn [rename_term];rewrite destination_bound_rename,standard_bound_rename;reflexivity. Qed.
Lemma limit_subst n t j sigma : subst_term sigma (limit n t j)=limit (subst_term sigma n) (subst_term sigma t) (subst_term sigma j).
Proof. unfold limit;cbn [subst_term];rewrite destination_bound_subst,standard_bound_subst;reflexivity. Qed.
Definition fixed_height:=ArithmeticTermTowerBounds.height (limit (Var 0) (Var 1) (Var 2)).
Definition tower_bound G A n t j (HN:derives G (Le n A)) (HT:derives G (Le t A)) (HJ:derives G (Le j A)) :
 derives G (Le (limit n t j) (ArithmeticTermTowerBounds.iterate fixed_height A)).
Proof.
 pose (sigma:=fun z=>match z with 0=>n|1=>t|_=>j end).
 assert (HB:forall z,derives G (Le (sigma z) A)) by (intros [|[|z]];assumption).
 pose proof (ArithmeticTermTowerBounds.expression_bound (limit (Var 0) (Var 1) (Var 2)) G sigma A HB) as HR.
 rewrite limit_subst in HR;exact HR.
Defined.
Definition destination_cover G n t j C (HC:derives G (Le (limit n t j) C)) : derives G (Le (destination_bound n t j) C).
Proof. eapply transitive;[apply extend_right|exact HC]. Defined.
Definition standard_cover G n t j C (HC:derives G (Le (limit n t j) C)) : derives G (Le (standard_bound n t j) C).
Proof. eapply transitive;[apply extend_left|exact HC]. Defined.
Definition recover G B R N T P H V S C U Q D X n t j u
 (MR:derives G (model B R (Succ B)))
 (MN:derives G (ArithmeticNormalizedFacts.model N R (Succ B) T (Succ N)))
 (MH:derives G (ArithmeticHeadPathProgram.model P T (Succ N) H))
 (MS:derives G (ArithmeticStandardProgram.model V H (Succ P) S))
 (SC:derives G (fact R (Succ B) Scope [n;t]))
 (HF:derives G (ArithmeticStandardProgram.fact V S n t j u))
 (MU:derives G (model C U (Succ C)))
 (MQ:derives G (ArithmeticNormalizedFacts.model C U (Succ C) Q (Succ C)))
 (MD:derives G (ArithmeticHeadPathProgram.model C Q (Succ C) D))
 (MX:derives G (ArithmeticStandardProgram.model C D (Succ C) X))
 (HC:derives G (Le (limit n t j) C)) :
 derives G (And (ArithmeticPairEnvelope.envelope (exponent n t j) u)
 (And (fact U (Succ C) Scope [n;u]) (ArithmeticStandardProgram.fact C X n t j u))).
Proof. eapply ArithmeticFixedStandardRecovery.fixed;
 [exact MR|exact MN|exact MH|exact MS|exact SC|exact HF|exact MU|exact MQ|exact MD|exact MX|eapply destination_cover;exact HC|eapply standard_cover;exact HC]. Defined.
End ArithmeticStandardRecoveryCapacity.
Print Assumptions ArithmeticStandardRecoveryCapacity.tower_bound.
Print Assumptions ArithmeticStandardRecoveryCapacity.recover.
