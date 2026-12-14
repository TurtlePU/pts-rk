(** Actual normal steps obey the original quadratic node bound. The auxiliary
    original-step model is constructed and eliminated inside EA. *)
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
From PTSrk.SelfConsistency Require Import ArithmeticWeakTargetNodesSyntax ArithmeticMultiplicationOrder.
From PTSrk.SelfConsistency Require Import ArithmeticOriginalStepNodeSyntax
 ArithmeticOriginalStepProgram ArithmeticWeakTargetNodeValues
 ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.
From PTSrk.SelfConsistency Require Import ArithmeticOriginalStepNodes
 ArithmeticNormalStepProgram ArithmeticNormalOriginal ArithmeticNormalizedFacts.
Module ArithmeticNormalStepNodes.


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
Import ArithmeticOriginalStepNodeSyntax.ArithmeticOriginalStepNodeSyntax
 ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions
 ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments.
Definition with_original G B R N T V Q C H K n t u s Z
 (MR:derives G (model B R (Succ B)))
 (MN:derives G (ArithmeticNormalizedFacts.model N R (Succ B) T (Succ N)))
 (MQ:derives G (ArithmeticNormalStepProgram.model V T (Succ N) Q))
 (MH:derives G (ArithmeticTermNodesProgram.model C H))
 (HC:derives G (capacity B V C K))
 (HT:derives G (count C H t s))
 (HF:derives G (ArithmeticNormalStepProgram.fact V Q ArithmeticNormalStepProgram.Step [n;t;u]))
 (HK:derives G (Le (square s) K))
 (MZ:derives G (ArithmeticOriginalStepProgram.model V R (Succ B) Z)) : derives G (result C H s u).
Proof.
 eapply (ArithmeticOriginalStepNodes.bounded G B R V Z C H K t n u s);
 [exact MR|exact MZ|exact MH|exact HC|exact HT| |exact HK].
 exact (ArithmeticNormalOriginal.same_carrier G N R (Succ B) T V Q Z n t u MN MQ MZ HF).
Defined.
Definition bounded G B R N T V Q C H K n t u s
 (MR:derives G (model B R (Succ B)))
 (MN:derives G (ArithmeticNormalizedFacts.model N R (Succ B) T (Succ N)))
 (MQ:derives G (ArithmeticNormalStepProgram.model V T (Succ N) Q))
 (MH:derives G (ArithmeticTermNodesProgram.model C H))
 (HC:derives G (capacity B V C K))
 (HT:derives G (count C H t s))
 (HF:derives G (ArithmeticNormalStepProgram.fact V Q ArithmeticNormalStepProgram.Step [n;t;u]))
 (HK:derives G (Le (square s) K)) : derives G (result C H s u).
Proof.
 pose proof (renaming _ _ Datatypes.S MR) as PMR;rewrite model_rename in PMR.
 pose proof (renaming _ _ Datatypes.S MN) as PMN;rewrite ArithmeticNormalizedFacts.model_rename in PMN.
 pose proof (renaming _ _ Datatypes.S MQ) as PMQ;rewrite ArithmeticNormalStepProgram.model_rename in PMQ.
 pose proof (renaming _ _ Datatypes.S MH) as PMH;rewrite ArithmeticTermNodesProgram.model_rename in PMH.
 pose proof (renaming _ _ Datatypes.S HC) as PHC;rewrite capacity_rename in PHC.
 pose proof (renaming _ _ Datatypes.S HT) as PHT;unfold count in PHT;rewrite ArithmeticTermNodesProgram.fact_rename in PHT.
 pose proof (renaming _ _ Datatypes.S HF) as PHF;rewrite ArithmeticNormalStepProgram.fact_rename in PHF.
 pose proof (renaming _ _ Datatypes.S HK) as PHK;cbn [rename_formula rename_term] in PHK.
 eapply ex_elim;[exact (ArithmeticOriginalStepProgram.exists_model G V R (Succ B))|].
 unfold shift_formula;rewrite result_rename.
 eapply (with_original _ (shift_term B) (shift_term R) (shift_term N) (shift_term T) (shift_term V)
 (shift_term Q) (shift_term C) (shift_term H) (shift_term K) (shift_term n) (shift_term t) (shift_term u) (shift_term s) (Var 0));
 [relax PMR|relax PMN|relax PMQ|relax PMH|relax PHC|relax PHT|relax PHF|relax PHK|eapply and_right;apply here].
Defined.
End ArithmeticNormalStepNodes.
Print Assumptions ArithmeticNormalStepNodes.bounded.
