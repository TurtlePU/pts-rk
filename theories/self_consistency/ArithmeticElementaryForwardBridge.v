(** Use both fixed inductions to read back the original forward state. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticCallBounds
 ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticInductionSyntax ArithmeticPrefixRules
 ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticStandardProgram.
From PTSrk.SelfConsistency Require Import ArithmeticStandardBranchPotential ArithmeticStandardBranchReserve ArithmeticUniformNormalCodeStep ArithmeticQuadraticEnvelope ArithmeticTermNodesProgram ArithmeticStrongInduction ArithmeticHeadRecoveryCapacity ArithmeticTermTowerBounds ArithmeticAdditionCancellation ArithmeticDigitBounds.
From PTSrk.SelfConsistency Require Import ArithmeticFixedForwardBudget ArithmeticFixedForwardModels ArithmeticNormalNodeEnvelope ArithmeticForwardState ArithmeticNormalHistorySyntax.
From PTSrk.SelfConsistency Require Import ArithmeticAffineIterationEnvelope ArithmeticStandardBounds.
From PTSrk.SelfConsistency Require Import ArithmeticFixedForwardInitial ArithmeticFixedForwardIteration ArithmeticFixedForwardInvariant ArithmeticFixedHistoryBudget ArithmeticFixedHistorySyntax ArithmeticFixedHistoryReadback ArithmeticFixedHistoryInitial ArithmeticFixedStandardReadback ArithmeticStandardRecoveryCapacity ArithmeticTermTowerBounds ArithmeticNormalizedFacts ArithmeticNormalizedProgram ArithmeticHornModelSubstitution ArithmeticNeutralTraceSetup ArithmeticDomainDeductions ArithmeticSuccessorDeductions ArithmeticClauseAssignments.
From PTSrk.SelfConsistency Require Import ArithmeticElementaryForwardSyntax ArithmeticElementaryForwardModels ArithmeticStandardChainSyntax ArithmeticNormalStepProgram ArithmeticFixedForwardSyntax.
Module ArithmeticElementaryForwardBridge.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticCallBounds.ArithmeticCallBounds
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution
 ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticPrefixRules.ArithmeticPrefixRules
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
 ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticUniversalBlocks.ArithmeticUniversalBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Import ArithmeticStrongInduction.ArithmeticStrongInduction
 ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds.
Import ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticClauseAssignments.ArithmeticClauseAssignments.

Import ArithmeticElementaryForwardSyntax.ArithmeticElementaryForwardSyntax ArithmeticElementaryForwardModels.ArithmeticElementaryForwardModels.
Definition initialize G f g (HB:derives G (base f g))
 (HQ:derives G (ArithmeticNormalStepProgram.model (steps f) (g 5) (Succ (steps f)) (g 13)))
 (HI:derives G (inputs f)) : derives G
 (ArithmeticFixedForwardSyntax.state (forward f g) (f 7) (f 6) (f 10) Zero (f 9)).
Proof.
 eapply (ArithmeticFixedForwardInitial.initialize G (forward f g) (f 0) (f 1) (f 2) (f 3) (f 4) (f 6) (f 10)).
 - exact (forward_conditions G f g HB HQ).
 - eapply and_left;exact HI.
 - eapply and_right;exact HI.
 - apply source_seed.
 - apply target_seed.
Defined.
Definition with_models G f g (HB:derives G (base f g))
 (HQ:derives G (ArithmeticNormalStepProgram.model (steps f) (g 5) (Succ (steps f)) (g 13)))
 (HK:derives G (ArithmeticNormalStepProgram.model (history_carrier f) (g 10) (Succ (history_carrier f)) (g 14)))
 (HI:derives G (inputs f)) (HD:derives G (destination f)) : derives G (result f).
Proof.
 pose proof (initialize G f g HB HQ HI) as HS.
 pose proof (ArithmeticFixedForwardInvariant.forward G (forward f g) (f 7) (f 6) (f 10) Zero (f 9) HS) as HF.
 pose proof (ArithmeticForwardState.normal_target G (main f) (g 0) (g 1) (g 2) (g 3) (f 5) (f 6) (f 7) (f 8) (f 9) (f 10) HF) as HN.
 pose proof (ArithmeticFixedForwardInvariant.entry_scope G (forward f g) Zero (f 10)
   (ArithmeticFixedForwardInvariant.target_entry G (forward f g) (f 7) (f 6) (f 10) Zero (f 9) HS)) as SC.
 pose proof (ArithmeticFixedForwardIteration.run G (forward f g) (f 7) (f 6) (f 10) Zero (f 9)
   (forward_conditions G f g HB HQ) HS) as HH.
 exact (ArithmeticFixedHistoryReadback.from_history G (history f g) (f 11) (f 12) (f 13) (f 14)
   (history_models G f g HB HQ HK) SC (normal_target G f g HB HQ HN) HD HH).
Defined.
End ArithmeticElementaryForwardBridge.
Print Assumptions ArithmeticElementaryForwardBridge.with_models.
