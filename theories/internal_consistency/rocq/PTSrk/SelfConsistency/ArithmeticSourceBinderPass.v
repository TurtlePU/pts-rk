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
From PTSrk.SelfConsistency Require Import ArithmeticSourceLocations ArithmeticSourceBinderSchedule.
From PTSrk.SelfConsistency Require Import ArithmeticSourceStageConstruction ArithmeticAdditionAssociativity ArithmeticDomainSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticSourceStageSelection ArithmeticGroundHornSyntax ArithmeticTypedSourceLambda.
From PTSrk.SelfConsistency Require Import ArithmeticSourceStageWitness.
From PTSrk.SelfConsistency Require Import ArithmeticSourceBinderLayout ArithmeticSourceStageTriple.
From PTSrk.SelfConsistency Require Import ArithmeticSourceBinderTrip ArithmeticSourceStageUse ArithmeticSourceCommonImages.
Module ArithmeticSourceBinderPass.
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

Import ArithmeticSourceLocations.ArithmeticSourceLocations.

Import ArithmeticSourceStageConstruction.ArithmeticSourceStageConstruction.

Local Ltac get H:=first [exact (and_left _ _ _ H)|let K:=constr:(and_right _ _ _ H) in get K].
Section Legs.
Context {G e a b s u v w} (T0:ArithmeticSourceBinderTrip.trip G e a b s u v w).
Definition in_domain:derives G (ArithmeticTypedSourceTransfer.includes (at_model a) (at_model u)).
Proof. eapply ArithmeticSourceStageSelection.between;[exact (ArithmeticSourceBinderTrip.segment T0)|exact (ArithmeticSourceBinderTrip.first T0)|exact (and_left _ _ _ (ArithmeticSourceBinderTrip.domain_paid T0))|
 rewrite (ArithmeticSourceBinderTrip.domain_at T0);apply ArithmeticAdditionCancellation.extend_right]. Defined.
Definition in_body:derives G (ArithmeticTypedSourceTransfer.includes (at_model u) (at_model w)).
Proof.
 apply (ArithmeticSourceStageSelection.between G e (raised 256 u) w);[exact (ArithmeticSourceBinderTrip.segment T0)|exact (ArithmeticSourceBinderTrip.domain_begin T0)|exact (and_left _ _ _ (ArithmeticSourceBinderTrip.body_paid T0))|].
 cbn [raised index];rewrite (ArithmeticSourceBinderTrip.domain_at T0),(ArithmeticSourceBinderTrip.body_at T0);unfold ArithmeticSourceBinderSchedule.body_end,ArithmeticSourceBinderSchedule.body_from,ArithmeticSourceBinderSchedule.extend_to.
 eapply transitive;[|apply ArithmeticAdditionCancellation.extend_right];eapply transitive;[apply (ArithmeticSourceBinderLayout.ordered 185)|apply (ArithmeticSourceBinderLayout.ordered 256)].
Defined.
Definition in_last:derives G (ArithmeticTypedSourceTransfer.includes (at_model w) (at_model b)).
Proof. apply (ArithmeticSourceStageSelection.between G e (raised 256 w) b);[exact (ArithmeticSourceBinderTrip.segment T0)|exact (ArithmeticSourceBinderTrip.head_begin T0)|exact (ArithmeticSourceBinderTrip.last T0)|apply (ArithmeticSourceBinderTrip.end_room T0 256);lia]. Defined.
Definition extension_step:index v=ArithmeticTowerFixedIteration.advance 185 (index (raised 256 u)).
Proof. cbn [index raised];rewrite (ArithmeticSourceBinderTrip.domain_at T0);exact (ArithmeticSourceBinderTrip.extended_at T0). Defined.
Definition body_step:index w=Add (index (raised 256 v)) s.
Proof. cbn [index raised];rewrite (ArithmeticSourceBinderTrip.extended_at T0);exact (ArithmeticSourceBinderTrip.body_at T0). Defined.
Definition domain_prefix n C D (H:derives G (ArithmeticTypedSourceImagePrefix.prefix (e 0) (e 1) (at_model a) n C D)):
 derives G (ArithmeticTypedSourceImagePrefix.prefix (e 0) (e 1) (at_model u) n C D).
Proof. eapply ArithmeticTypedSourceImageContext.prefix_up;[exact in_domain|exact H]. Defined.
Definition extended n C D A A' g gv U da ia ea ja (M:ArithmeticSourceTreeInduction.certificate G e)
 (P:derives G (ArithmeticTypedSourceImagePrefix.prefix (e 0) (e 1) (at_model a) n C D))
 (H:derives G (ArithmeticTypedSourceImages.pair (at_model u) n D A A' U da ia ea ja g gv)):
 derives G (ArithmeticTypedSourceImagePrefix.prefix (e 0) (e 1) (at_model v) (Succ n) (binary GExtend C A) (binary GExtend D U)).
Proof. apply (ArithmeticSourceStageUse.extend_at G e (raised 256 u) v n C D A U da ia g gv);[exact M|exact (ArithmeticSourceBinderTrip.segment T0)|exact (ArithmeticSourceBinderTrip.domain_begin T0)|
 eapply and_left;exact (ArithmeticSourceBinderTrip.extension_paid T0)|exact extension_step|exact (domain_prefix _ _ _ P)|eapply and_left;exact H|eapply and_left;eapply and_right;exact H]. Defined.
Definition domain b0 z C n D A A' g (I:derives G (child ArithmeticSourcePacketWindow.template e s (ArithmeticSourcePacketAccess.claim b0 z C A A' (sort g))))
 (N:derives G (fact (e 1) (Succ (e 0)) Natural [z;n])) (P:derives G (ArithmeticTypedSourceImagePrefix.prefix (e 0) (e 1) (at_model a) n C D)):
 derives G (ArithmeticSourceEqualityPackets.equality (at_model u) n D A (ArithmeticSourceCommonImages.rhs b0 A A') (sort g)).
Proof. apply ArithmeticSourceCommonImages.as_equality;eapply ArithmeticSourceStageUse.premise;[exact I|exact (ArithmeticSourceBinderTrip.segment T0)|exact (ArithmeticSourceBinderTrip.first T0)|eapply and_left;exact (ArithmeticSourceBinderTrip.domain_paid T0)|
 rewrite (ArithmeticSourceBinderTrip.domain_at T0);apply ArithmeticOrderDeductions.reflexive|exact N|exact P]. Defined.
Definition body b0 z C n D x y A (I:derives G (child ArithmeticSourcePacketWindow.template e s (ArithmeticSourcePacketAccess.claim b0 z C x y A)))
 (N:derives G (fact (e 1) (Succ (e 0)) Natural [z;n])) (P:derives G (ArithmeticTypedSourceImagePrefix.prefix (e 0) (e 1) (at_model v) n C D)):
 derives G (ArithmeticSourceEqualityPackets.equality (at_model w) n D x (ArithmeticSourceCommonImages.rhs b0 x y) A).
Proof. apply ArithmeticSourceCommonImages.as_equality;eapply (ArithmeticSourceStageUse.premise G b0 e (raised 256 v) w);[exact I|exact (ArithmeticSourceBinderTrip.segment T0)|exact (ArithmeticSourceBinderTrip.body_begin T0)|
 eapply and_left;exact (ArithmeticSourceBinderTrip.body_paid T0)|rewrite body_step;apply ArithmeticOrderDeductions.reflexive|exact N|exact P]. Defined.
End Legs.
End ArithmeticSourceBinderPass.
Print Assumptions ArithmeticSourceBinderPass.extended.
Print Assumptions ArithmeticSourceBinderPass.domain.
Print Assumptions ArithmeticSourceBinderPass.body.
