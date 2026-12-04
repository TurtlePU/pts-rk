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
From PTSrk.SelfConsistency Require Import ArithmeticStandardRecoveryCapacity ArithmeticNormalizedModelExistence.
From PTSrk.SelfConsistency Require Import ArithmeticUniformStandardBound ArithmeticRawNormalRecoverySyntax ArithmeticConstructedStandardReadbackSyntax ArithmeticNormalizedProgram.
From PTSrk.SelfConsistency Require Import ArithmeticStandardReadbackBudget ArithmeticRawNormalRecovery ArithmeticConstructedStandardReadback ArithmeticCommonStandardChain ArithmeticHistoryStandardOutput ArithmeticStandardChainSyntax ArithmeticFiniteSetActions.
Module ArithmeticBoundedStandardReadback.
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

Import ArithmeticStandardReadbackBudget.ArithmeticStandardReadbackBudget.
Definition with_chain G f U Q D X (HI:derives G (inputs f))
 (HM:derives G (ArithmeticStandardChainSyntax.common (carrier (f 8) (f 9) (f 10)) U Q D X)) : derives G (output f).
Proof.
 pose proof (and_left _ _ _ HI) as SI.
 pose proof (and_left _ _ _ SI) as MR.
 pose proof (and_left _ _ _ (and_right _ _ _ SI)) as MN.
 pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ SI))) as MH.
 pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ SI)))) as MS.
 pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ SI))))) as SC.
 pose proof (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ SI))))) as HF.
 pose proof (ArithmeticStandardChainSyntax.original G _ _ _ _ U Q D X HM) as MU.
 pose proof (ArithmeticStandardChainSyntax.normal G _ _ _ _ U Q D X HM) as MQ.
 pose proof (ArithmeticStandardChainSyntax.head G _ _ _ _ U Q D X HM) as MD.
 pose proof (ArithmeticStandardChainSyntax.standard G _ _ _ _ U Q D X HM) as MX.
 pose proof (ArithmeticStandardRecoveryCapacity.recover G (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7)
 (carrier (f 8) (f 9) (f 10)) U Q D X (f 8) (f 9) (f 10) (f 11)
 MR MN MH MS SC HF MU MQ MD MX (standard_cover G (f 8) (f 9) (f 10))) as REC.
 unfold output;eapply (ArithmeticConstructedStandardReadback.from_point _ _ U Q D X _ _ (f 10)).
 apply and_intro;[exact HM|apply and_intro;[eapply and_right;eapply and_right;exact REC|]].
 eapply (ArithmeticRawNormalRecovery.recover _ true (f 2) (f 1) (Succ (f 0)) (f 3)
 (carrier (f 8) (f 9) (f 10)) U (carrier (f 8) (f 9) (f 10)) Q (scope_query (f 8) (f 9) (f 10)));
 [exact MN|exact MU|exact MQ|apply normal_cover|eapply and_right;exact HI|
 eapply and_left;eapply and_right;exact REC|].
 apply scope_bound;eapply and_left;exact REC.
Defined.
Definition construct G f (HI:derives G (inputs f)) : derives G (output f).
Proof.
 pose proof (push 4 (ArithmeticFiniteSetActions.capacity (Succ (carrier (f 8) (f 9) (f 10)))) G _ HI) as PI;
 unfold raise in PI;rewrite inputs_rename in PI.
 pose proof (ArithmeticCommonStandardChain.construct G (carrier (f 8) (f 9) (f 10))) as EX.
 unfold ArithmeticCommonStandardChain.package in EX.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact EX];unfold raise;rewrite output_rename.
 eapply (with_chain _ (fun z=>up 4 (f z)) (Var 3) (Var 2) (Var 1) (Var 0));[apply under;exact PI|].
 unfold up;rewrite <-carrier_rename;apply here.
Defined.
Definition sentence:=ArithmeticQuantifierBlocks.alls 12
 (Imp (inputs (fun z=>Var (11-z))) (output (fun z=>Var (11-z)))).
Definition closed : derives [] sentence.
Proof. unfold sentence;do 12 apply all_intro;apply imp_intro,construct,here. Defined.
End ArithmeticBoundedStandardReadback.
Print Assumptions ArithmeticBoundedStandardReadback.closed.
Print Assumptions ArithmeticBoundedStandardReadback.with_chain.
