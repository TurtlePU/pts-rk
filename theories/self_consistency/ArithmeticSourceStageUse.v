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
From PTSrk.SelfConsistency Require Import ArithmeticSourceStageSelection ArithmeticModelCarrier.
Module ArithmeticSourceStageUse.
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

Local Ltac find_field H:=first [exact (and_left _ _ _ H)|let K:=constr:(and_right _ _ _ H) in find_field K].
Definition ambient_room G e (H:ArithmeticSourceTreeInduction.assumptions G ArithmeticSourceBottomObservation.ambient e):derives G (room e).
Proof. unfold ArithmeticSourceTreeInduction.assumptions,ArithmeticSourceBottomObservation.ambient in H;cbn [subst_formula] in H;unfold ArithmeticSourceModelWitnesses.limit in H;rewrite ArithmeticTermTowerBounds.iterate_subst in H;
 unfold room;eapply right_equality;[apply symmetry;exact H|apply ArithmeticOrderDeductions.reflexive]. Defined.
Definition original G e s op xs (M:ArithmeticSourceTreeInduction.certificate G e) (H:derives G (funded e s))
 (K:derives G (fact (e 1) (Succ (e 0)) op xs)):
 derives G (fact (syntax_table (at_model s)) (Succ (syntax_bound (at_model s))) op xs).
Proof. eapply ArithmeticModelCarrier.original_fact;[|exact M|apply original_model;apply (conditions_at _ e);do 2 eapply and_left;exact H|exact K].
 eapply transitive;[eapply and_left;eapply and_right;exact H|];eapply transitive;[eapply and_right;eapply and_left;exact H|apply ArithmeticTypedModelSyntax.syntax_cover]. Defined.
Definition prefix_bounds G e s n C D (I:derives G (begins e s)) (P:derives G (ArithmeticTypedSourceImagePrefix.prefix (e 0) (e 1) (at_model s) n C D)):
 derives G (And (Le n (e 2)) (Le D (e 2))).
Proof.
 pose proof (and_left _ _ _ P) as WF;pose proof (and_right _ _ _ I) as H;pose proof (and_left _ _ _ I) as M.
 assert (Z:derives G (ArithmeticTypedSourceLeafPackets.fits (e 2) (fields s))) by (find_field M).
 assert (X:derives G (Le (normal_bound (at_model s)) (e 2))) by
 (eapply transitive;[find_field H|exact (ArithmeticSourceBottomObservation.nth_bound _ _ _ Z 1)]).
 apply and_intro;[eapply transitive;[apply reflects;exact (field_bound _ _ _ _ _ 0 WF)|exact X]|
 eapply transitive;[apply reflects;exact (field_bound _ _ _ _ _ 1 WF)|exact X]].
Defined.
Definition premise G b e a s z C t u T d n D (H:derives G (child ArithmeticSourcePacketWindow.template e d (ArithmeticSourcePacketAccess.claim b z C t u T)))
 (Sg:derives G (supplied e)) (B:derives G (begins e a)) (E:derives G (ends e s)) (L:derives G (Le (Add (index a) d) (index s)))
 (Z:derives G (fact (e 1) (Succ (e 0)) Natural [z;n])) (P:derives G (ArithmeticTypedSourceImagePrefix.prefix (e 0) (e 1) (at_model a) n C D)):
 derives G (ArithmeticSourcePacketAccess.value b (at_model s) n D t u T).
Proof. pose proof (prefix_bounds _ _ _ _ _ _ B P) as K;eapply ArithmeticSourceLocations.infer;[exact H|exact Sg|exact B|exact E|exact L|
 apply and_intro;[exact Z|exact P]|eapply and_left;exact K|eapply and_right;exact K]. Defined.
Definition extend_at G e a b n C D A U d j g v (M:ArithmeticSourceTreeInduction.certificate G e) (SG:derives G (supplied e))
 (BA:derives G (begins e a)) (EB:derives G (ends e b)) (Step:index b=ArithmeticTowerFixedIteration.advance 185 (index a))
 (P:derives G (ArithmeticTypedSourceImagePrefix.prefix (e 0) (e 1) (at_model a) n C D)) (N:derives G (nat_value (at_model a) g v))
 (HA:derives G (ArithmeticTypedSourceImages.image (at_model a) n D A (sort g) U d j)):
 derives G (ArithmeticTypedSourceImagePrefix.prefix (e 0) (e 1) (at_model b) (Succ n) (binary GExtend C A) (binary GExtend D U)).
Proof.
 pose proof (and_left _ _ _ BA) as X;pose proof (and_left _ _ _ EB) as Y;pose proof (and_right _ _ _ BA) as Z.
 eapply (ArithmeticTypedSourceImageContext.extend _ _ _ _ _ _ _ _ _ (index a) (digit a) (digit b));[exact M|
 apply ArithmeticTypedSourceTransfer.joint;exact (conditions_at _ _ _ X)|apply ArithmeticTypedSourceTransfer.joint;exact (conditions_at _ _ _ Y)|exact SG|
 rewrite <-Step;find_field Y|find_field X|rewrite <-Step;find_field Y|find_field Z|find_field Z|find_field Z|
 eapply transitive;[exact (and_right _ _ _ EB)|apply ArithmeticTypedModelSyntax.syntax_cover]|
 eapply transitive;[exact (and_right _ _ _ EB)|apply ArithmeticTypedModelSyntax.normal_cover]|exact P|exact N|exact HA].
Defined.
End ArithmeticSourceStageUse.
Print Assumptions ArithmeticSourceStageUse.premise.
Print Assumptions ArithmeticSourceStageUse.extend_at.
