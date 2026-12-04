(** The two output carriers for one binder fit 185 positions after the input in the same literal EA tower segment. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticPrefixRules
  ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax
  ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts
  ArithmeticNumericEnvelopes ArithmeticNaturalModelRecovery ArithmeticScopeCarrier.
From PTSrk.SelfConsistency Require Import ArithmeticDomainDeductions ArithmeticStrongInduction ArithmeticDigitBounds ArithmeticAdditionCancellation ArithmeticSuccessorDeductions ArithmeticPairDeductions ArithmeticCallSyntax ArithmeticCallBounds ArithmeticCallCongruence ArithmeticHornProofs ArithmeticHornCases ArithmeticClauseArguments ArithmeticBinaryConstructors ArithmeticScopeConstructors ArithmeticScopeClauseViews ArithmeticStructuralCallBounds ArithmeticQuantifierBlocks.
From PTSrk.SelfConsistency Require Import StructuralCodes ArithmeticHornModelSubstitution ArithmeticFiniteSetActions ArithmeticFormulaScopes ArithmeticFiniteComprehension ArithmeticTreeDeductions ArithmeticCheckerRules ArithmeticCallCongruence ArithmeticFiniteLeastRelation ArithmeticFactTransport ArithmeticArgumentPruning ArithmeticClauseAssignments ArithmeticWitnessAssignments ArithmeticTraceFiniteModel ArithmeticTraceInputBounds ArithmeticCheckerArithmetization ArithmeticOriginalModelExistence ArithmeticProfileConstruction ArithmeticTerminalWorkerProfile ArithmeticPartialWorkerProfile.
From PTSrk.SelfConsistency Require Import ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticNormalizedFacts ArithmeticNormalizedProgram ArithmeticReadbackFunctionality ArithmeticNormalReadIdentity ArithmeticNormalizedConstruction ArithmeticDigitSubstitution.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourcePackets ArithmeticTypedSortRule ArithmeticTypingLocalConstructors ArithmeticNormalConstructors ArithmeticReadbackConstructors ArithmeticNumericConstructors ArithmeticNormalEnvironmentBounds.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceLeafPackets.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceBinderPackets ArithmeticTypedSourceProductGrade.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceLambda ArithmeticNormalLookupValues ArithmeticNaturalHeadRecovery.
From PTSrk.SelfConsistency Require Import ArithmeticContextInsertionSyntax ArithmeticReadbackScopeSyntax ArithmeticModelCarrier ArithmeticTypedSourcePrefix ArithmeticTypingShiftSetup ArithmeticTypingShiftModels ArithmeticTypingShiftCarrier ArithmeticTypingShiftHeads ArithmeticTypingShiftWitnesses ArithmeticTypingShift ArithmeticTypingShiftTransport ArithmeticInsertionConstructors ArithmeticShiftOutputSyntax ArithmeticLookupConstructors ArithmeticRelativeModelCarrier.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceWeakening ArithmeticLookupViews ArithmeticScopeSerialization ArithmeticContextSerialization ArithmeticSerializationBounds.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourcePrefixExtension ArithmeticContextInsertionBounds ArithmeticContextInsertionCarrier ArithmeticInsertionScopeSteps ArithmeticLookupShiftCarrier ArithmeticSubstitutionTransportCarrier ArithmeticReadbackShiftCarrier ArithmeticTypingShiftAllModels ArithmeticTypingShiftModelLimits ArithmeticTypingShiftModelSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceTransfer ArithmeticTypedSourcePrefixStage.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceContextExtension ArithmeticTermTowerBounds ArithmeticTypingShiftModelHeights ArithmeticBoundedDigits ArithmeticTowerSyntax ArithmeticTowerFixedIteration ArithmeticTowerRowSyntax ArithmeticFiniteSetActions.
Module ArithmeticTypedSourceContextBudget.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax
  ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax
  ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments
  ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes.

Import ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallCongruence.ArithmeticCallCongruence ArithmeticHornProofs.ArithmeticHornProofs ArithmeticHornCases.ArithmeticHornCases ArithmeticClauseArguments.ArithmeticClauseArguments ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticScopeConstructors.ArithmeticScopeConstructors ArithmeticScopeClauseViews.ArithmeticScopeClauseViews ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks.

Import StructuralCodes ArithmeticClauseArguments.ArithmeticClauseArguments ArithmeticTreeCodes.ArithmeticTreeCodes.
Import ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax.ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Import ArithmeticTypedSourcePackets.ArithmeticTypedSourcePackets ArithmeticNormalizedProgram.ArithmeticNormalizedProgram.
Import ArithmeticTypedSourceLeafPackets.ArithmeticTypedSourceLeafPackets.
Import ArithmeticTypedSourceBinderPackets.ArithmeticTypedSourceBinderPackets.

Import ArithmeticTypedSourcePrefix.ArithmeticTypedSourcePrefix.
Import ArithmeticTypedSourceWeakening.ArithmeticTypedSourceWeakening.
Module L:=ArithmeticTypingShiftModelLimits.ArithmeticTypingShiftModelLimits.
Import ArithmeticTypedSourceTransfer.ArithmeticTypedSourceTransfer ArithmeticTowerRowSyntax.ArithmeticTowerRowSyntax.

Definition costs G B : derives G (And (Le (L.output_limit B) (ArithmeticTermTowerBounds.iterate 185 B))
 (Le (L.typing_limit B) (ArithmeticTermTowerBounds.iterate 185 B))).
Proof.
 pose proof (ArithmeticTermTowerBounds.expression_bound (L.output_limit (Var 0)) G (fun _=>B) B (fun _=>reflexive G B)) as O.
 pose proof (ArithmeticTermTowerBounds.expression_bound (L.typing_limit (Var 0)) G (fun _=>B) B (fun _=>reflexive G B)) as T.
 rewrite L.output_limit_subst,ArithmeticTypingShiftModelHeights.output_height in O.
 rewrite L.typing_limit_subst,ArithmeticTypingShiftModelHeights.typing_height in T.
 apply and_intro;[eapply transitive;[exact O|apply ArithmeticTermTowerBounds.height_monotone;lia]|exact T].
Defined.
Theorem extend G W R P Q h M b t k B Z n C D A U d j g v
 (MR:derives G (model W R (Succ W))) (MP:derives G (models P)) (MQ:derives G (models Q))
 (SEG:derives G (ArithmeticTowerSyntax.segment h M b t))
 (STEP:derives G (Le (ArithmeticTowerFixedIteration.advance 185 k) h))
 (START:derives G (ArithmeticBoundedDigits.digitF t b k B))
 (END:derives G (ArithmeticBoundedDigits.digitF t b (ArithmeticTowerFixedIteration.advance 185 k) Z))
 (BW:derives G (Le W B)) (BP:derives G (Le (syntax_bound P) B)) (BN:derives G (Le (normal_bound P) B))
 (BO:derives G (Le Z (syntax_bound Q))) (BT:derives G (Le Z (normal_bound Q)))
 (PF:derives G (prefix W R P n C D)) (N:derives G (nat_value P g v)) (HB:derives G (body P n D A (sort g) U d j)):
 derives G (prefix W R Q (Succ n) (ext C A) (ext D U)).
Proof.
 pose proof (ArithmeticTowerFixedIteration.repeated 185 G h M b t k Z B SEG STEP END START) as E.
 pose proof (costs G B) as H.
 eapply ArithmeticTypedSourceContextExtension.extend;[exact MR|exact MP|exact MQ|exact BW|exact BP|exact BN| | |exact PF|exact N|exact HB].
 - eapply transitive;[eapply right_equality;[apply symmetry;exact E|eapply and_left;exact H]|exact BO].
 - eapply transitive;[eapply right_equality;[apply symmetry;exact E|eapply and_right;exact H]|exact BT].
Qed.
End ArithmeticTypedSourceContextBudget.
Print Assumptions ArithmeticTypedSourceContextBudget.extend.
