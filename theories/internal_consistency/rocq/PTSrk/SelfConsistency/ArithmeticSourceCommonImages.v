From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticPrefixRules
  ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax
  ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts
  ArithmeticNumericEnvelopes ArithmeticNaturalModelRecovery ArithmeticScopeCarrier.
From PTSrk.SelfConsistency Require Import ArithmeticDomainDeductions ArithmeticStrongInduction ArithmeticDigitBounds ArithmeticAdditionCancellation ArithmeticSuccessorDeductions ArithmeticPairDeductions ArithmeticCallSyntax ArithmeticCallBounds ArithmeticCallCongruence ArithmeticHornProofs ArithmeticHornCases ArithmeticClauseArguments ArithmeticBinaryConstructors ArithmeticScopeConstructors ArithmeticScopeClauseViews ArithmeticStructuralCallBounds ArithmeticQuantifierBlocks.
From PTSrk.SelfConsistency Require Import StructuralCodes ArithmeticHornModelSubstitution ArithmeticFiniteSetActions ArithmeticFormulaScopes ArithmeticFiniteComprehension ArithmeticTreeDeductions ArithmeticCheckerRules ArithmeticCallCongruence ArithmeticFiniteLeastRelation ArithmeticFactTransport ArithmeticArgumentPruning ArithmeticClauseAssignments ArithmeticWitnessAssignments ArithmeticTraceFiniteModel ArithmeticTraceInputBounds ArithmeticCheckerArithmetization ArithmeticOriginalModelExistence ArithmeticProfileConstruction ArithmeticTerminalWorkerProfile ArithmeticPartialWorkerProfile.
From PTSrk.SelfConsistency Require Import ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticNormalizedFacts ArithmeticNormalizedProgram ArithmeticReadbackFunctionality ArithmeticNormalReadIdentity ArithmeticNormalizedConstruction ArithmeticDigitSubstitution.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourcePackets ArithmeticTypedSourceImages.
From PTSrk.SelfConsistency Require Import ArithmeticSourceEqualityPackets ArithmeticSourcePremiseInduction ArithmeticTypedSourceImagePrefix ArithmeticTypedModelSyntax ArithmeticTypedLiftModelActions ArithmeticTowerRowSyntax ArithmeticTowerSyntax ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution ArithmeticTypedSourceTreeViews ArithmeticTypedSourceApplicationRules.
From PTSrk.SelfConsistency Require Import ArithmeticSourcePacketWindow ArithmeticAdditionOrder.
From PTSrk.SelfConsistency Require Import ArithmeticWorkerBodyEnvironment ArithmeticWorkerBodyRows ArithmeticTermTowerBounds ArithmeticTowerFixedIteration ArithmeticTypedSourceTransfer ArithmeticTowerRowSyntax ArithmeticNumeralDeductions ArithmeticProductComparison.
From PTSrk.SelfConsistency Require Import ArithmeticSourceWindowBudget ArithmeticSourcePacketAccess ArithmeticTypedSourceLeafPackets ArithmeticTypedSourceImageBinders ArithmeticTypedSourceImageContext ArithmeticNormalizedProgram.
From PTSrk.SelfConsistency Require Import ArithmeticSourceLeafBudget ArithmeticNaturalHeadRecovery ArithmeticNaturalFunctionality.
From PTSrk.SelfConsistency Require Import ArithmeticSourceWindowLeaves ArithmeticSourceStructuralRules ArithmeticSourcePacketIntroduction ArithmeticSourceTreeInduction ArithmeticHornInstanceSyntax ArithmeticClauseInvariant.
From PTSrk.SelfConsistency Require Import ArithmeticSourceModelWitnesses ArithmeticBottomReadback ArithmeticSourceJudgmentFields ArithmeticSourceRootReserve.
From PTSrk.SelfConsistency Require Import ArithmeticSourceBottomObservation ArithmeticSourceModelWitnesses ArithmeticTypedSourceTreeViews.
From PTSrk.SelfConsistency Require Import ArithmeticSourceBottomModels ArithmeticSourceModelWitnesses ArithmeticTypedSourceLambda.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceImages ArithmeticSourceConversion ArithmeticSourceEqualityPackets ArithmeticSourcePacketAccess.
Module ArithmeticSourceCommonImages.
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
Import ArithmeticTypedSourcePackets.ArithmeticTypedSourcePackets ArithmeticTypedSourceImages.ArithmeticTypedSourceImages.
Import ArithmeticSourcePremiseInduction.ArithmeticSourcePremiseInduction.

Import ArithmeticNormalizedProgram.ArithmeticNormalizedProgram.

Import ArithmeticClauseInvariant.ArithmeticClauseInvariant.

Definition rhs (equality:bool) (t u:term):=if equality then u else t.
Definition as_equality G b P n D t u A (H:derives G (ArithmeticSourcePacketAccess.value b P n D t u A)):derives G (ArithmeticSourceEqualityPackets.equality P n D t (rhs b t u) A).
Proof. destruct b;[exact H|apply ArithmeticSourceEqualityPackets.reflexive;exact H]. Defined.
Definition left_packet G P n D t u A (H:derives G (ArithmeticSourceEqualityPackets.equality P n D t u A)):derives G (ArithmeticTypedSourceImages.packet P n D t A).
Proof. eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact H];unfold raise;rewrite ArithmeticTypedSourceImages.packet_rename;eapply ArithmeticTypedSourceImages.pack;eapply and_left;apply here. Defined.
Definition result G b P n D t u A (H:derives G (ArithmeticSourceEqualityPackets.equality P n D t u A)):derives G (ArithmeticSourcePacketAccess.value b P n D t u A).
Proof. destruct b;[exact H|eapply left_packet;exact H]. Defined.
Definition both G P n D t u S d i k j g v B (H:derives G (ArithmeticTypedSourceImages.pair P n D t u S d i k j g v))
 (C:derives G (nat_value P g v)->derives G (ArithmeticTypedSourceImages.image P n D t (sort g) S d i)->
 derives G (ArithmeticTypedSourceImages.image P n D u (sort g) S k j)->derives G B):derives G B.
Proof. apply C;[eapply and_left;exact H|eapply and_left;eapply and_right;exact H|do 2 eapply and_right;exact H]. Defined.
Definition transport G P Q n D t u S d i k j g v (I:derives G (ArithmeticTypedSourceTransfer.includes P Q))
 (H:derives G (ArithmeticTypedSourceImages.pair P n D t u S d i k j g v)):derives G (ArithmeticTypedSourceImages.pair Q n D t u S d i k j g v).
Proof. apply and_intro;[eapply (ArithmeticTypedSourceTransfer.numeric _ _ _ Natural);[exact I|eapply and_left;exact H]|apply and_intro];
 eapply ArithmeticTypedSourceImages.image_up;[exact I|eapply and_left;eapply and_right;exact H|exact I|do 2 eapply and_right;exact H]. Defined.
Definition observe G P n D t u g v B (M:derives G (conditions P)) (N:derives G (nat_value P g v))
 (H:derives G (ArithmeticSourceEqualityPackets.equality P n D t u (sort g)))
 (C:forall J f S d i k j,ArithmeticSourceModelWitnesses.extends G J f->
 derives J (ArithmeticTypedSourceImages.pair (rename_parameters f P) (rename_term f n) (rename_term f D) (rename_term f t) (rename_term f u) S d i k j (rename_term f g) (rename_term f v))->
 derives J (rename_formula f B)):derives G B.
Proof.
 pose proof (push 10 (bound P) G _ M) as MM;unfold raise in MM;rewrite conditions_rename in MM.
 pose proof (push 10 (bound P) G _ N) as NN;unfold raise,nat_value in NN;rewrite fact_rename in NN.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact H];unfold raise;eapply (C _ (fun z=>10+z) (Var 7) (Var 5) (Var 4) (Var 8) (Var 9));[apply ArithmeticSourceModelWitnesses.under_block|].
 eapply (ArithmeticSourceConversion.sorted_classifier _ _ _ _ _ _ _ Var _);[apply under;exact MM|apply under;exact NN|apply here].
Defined.
Definition at_point G P n D t u A B (H:derives G (ArithmeticSourceEqualityPackets.equality P n D t u A))
 (C:forall J f w,ArithmeticSourceModelWitnesses.extends G J f->
 derives J (ArithmeticSourceEqualityPackets.equality_point (rename_parameters f P) (rename_term f n) (rename_term f D) (rename_term f t) (rename_term f u) (rename_term f A) w)->
 derives J (rename_formula f B)):derives G B.
Proof. eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact H];unfold raise;eapply (C _ (fun z=>10+z) Var);[apply ArithmeticSourceModelWitnesses.under_block|apply here]. Defined.
End ArithmeticSourceCommonImages.
Print Assumptions ArithmeticSourceCommonImages.observe.
Print Assumptions ArithmeticSourceCommonImages.left_packet.
