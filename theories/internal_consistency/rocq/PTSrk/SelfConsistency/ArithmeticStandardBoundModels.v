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
From PTSrk.SelfConsistency Require Import ArithmeticStandardDataBudget ArithmeticStandardRecoverySyntax ArithmeticStandardRecoveryConditions ArithmeticStandardRecoveryBudget.
From PTSrk.SelfConsistency Require Import ArithmeticStandardBoundSyntax ArithmeticNumeralDeductions.
Module ArithmeticStandardBoundModels.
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
Import ArithmeticStandardBoundSyntax.ArithmeticStandardBoundSyntax.
Definition lifted G f U Z H S
 (HI:derives G (inputs f)) (MU:derives G (original f U)) (MZ:derives G (normal f U Z))
 (MH:derives G (path f Z H)) (MS:derives G (standard f H S)) :
 derives G (And (fact U (Succ (original_bound (f 0) (f 14) (f 15) (f 16))) Scope [f 14;f 15])
 (ArithmeticStandardProgram.fact (f 6) S (f 14) (f 15) (f 16) (f 17))).
Proof.
 pose proof (source_original G f HI) as MR.
 pose proof (source_normal G f HI) as MN.
 pose proof (source_head G f HI) as MD.
 pose proof (source_standard G f HI) as MT.
 pose proof (ArithmeticModelCarrier.original_included G _ _ _ _ (original_cover G _ _ _ _) MR MU) as IR.
 pose proof (ArithmeticRelativeModelCarrier.included_models G ArithmeticNormalizedProgram.program
 (f 2) (f 2) (f 1) (Succ (f 0)) U (Succ (original_bound (f 0) (f 14) (f 15) (f 16)))
 (f 3) Z (reflexive G _) (successor_monotone G _ _ (original_cover G _ _ _ _)) IR MN MZ) as IZ.
 pose proof (ArithmeticRelativeModelCarrier.included_models G ArithmeticHeadPathProgram.program
 (f 4) (f 4) (f 3) (Succ (f 2)) Z (Succ (f 2)) (f 5) H (reflexive G _) (reflexive G _) IZ MD MH) as IH.
 pose proof (ArithmeticRelativeModelCarrier.included_models G ArithmeticStandardProgram.program
 (f 6) (f 6) (f 5) (Succ (f 4)) H (Succ (f 4)) (f 7) S (reflexive G _) (reflexive G _) IH MT MS) as IS.
 apply and_intro.
 - eapply ArithmeticModelCarrier.original_fact;[apply original_cover|exact MR|exact MU|exact (source_scope G f HI)].
 - pose proof (source_fact G f HI) as HF.
   apply and_intro;[eapply and_left;exact HF|].
   eapply ArithmeticPositiveMonotonicity.use_included;[exact IS|eapply and_left;exact HF|eapply and_right;exact HF].
Defined.
Definition ready G f U Z H S Q D
 (HI:derives G (inputs f)) (MU:derives G (original f U)) (MZ:derives G (normal f U Z))
 (MH:derives G (path f Z H)) (MS:derives G (standard f H S))
 (MQ:derives G (steps f Z Q)) (MD:derives G (counts f D)) :
 derives G (ArithmeticStandardRecoveryConditions.conditions (parameters f U Z H S Q D)).
Proof.
 assert (ND:derives G (ArithmeticNormalNodeEnvelope.models
 (original_bound (f 0) (f 14) (f 15) (f 16)) U (f 2) Z (step_bound (f 4)) Q
 (count_bound (f 0) (f 4) (f 14) (f 15) (f 16)) D (nodes (f 15) (f 16)))).
 { apply and_intro;[exact MU|apply and_intro;[exact MZ|apply and_intro;[exact MQ|apply and_intro;[exact MD|apply extend_left]]]]. }
 assert (CD:derives G (ArithmeticUniformNormalCodeStep.models
 (original_bound (f 0) (f 14) (f 15) (f 16)) U (f 2) Z (step_bound (f 4)) Q
 (count_bound (f 0) (f 4) (f 14) (f 15) (f 16)) D
 (context (f 14) (f 15) (f 16)) (nodes (f 15) (f 16)) (exponent (f 14) (f 15) (f 16)))).
 { apply and_intro.
 - apply and_intro;[exact MU|apply and_intro;[exact MD|apply and_intro;[apply numeral_cover|apply and_intro;[|apply count_cover]]]].
   apply ArithmeticScopeModelRecovery.data_cover,scope_cover.
 - apply and_intro;[exact MZ|apply and_intro;[exact MQ|apply scope_cover]]. }
 apply and_intro;[exact ND|apply and_intro;[exact CD|apply and_intro;[exact MH|apply and_intro;[exact MS|apply and_intro;[apply reflexive|apply and_intro;[apply reflexive|apply and_intro]]]]]].
 - eapply transitive;[|apply extend_left].
   apply ArithmeticNumeralDeductions.order;change (5<=16);lia.
 - apply and_intro;[exact (destination_original G f HI)|apply and_intro;[exact (destination_normal G f HI)|apply and_intro;[exact (destination_head G f HI)|apply and_intro;[exact (destination_standard G f HI)|apply and_intro]]]].
   + eapply transitive;[apply extend_right|exact (destination_capacity G f HI)].
   + exact (standard_capacity G f HI).
Defined.
End ArithmeticStandardBoundModels.
Print Assumptions ArithmeticStandardBoundModels.lifted.
Print Assumptions ArithmeticStandardBoundModels.ready.
