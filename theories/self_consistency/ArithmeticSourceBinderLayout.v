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
Module ArithmeticSourceBinderLayout.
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

Definition grant e a b s:=formulas [supplied e;room e;begins e a;ends e b;Le (ArithmeticSourceBinderSchedule.finish (index a) s) (index b)].
Definition choices e i s:=formulas [ArithmeticSourceStageWitness.witness e (ArithmeticSourceBinderSchedule.domain_end i s);ArithmeticSourceStageWitness.witness e (ArithmeticSourceBinderSchedule.extend_to i s);ArithmeticSourceStageWitness.witness e (ArithmeticSourceBinderSchedule.body_end i s)].
Local Ltac get H:=first [exact (and_left _ _ _ H)|let K:=constr:(and_right _ _ _ H) in get K].
Definition ordered k G x:derives G (Le x (ArithmeticTowerFixedIteration.advance k x)).
Proof. eapply right_equality;[apply symmetry,ArithmeticTowerFixedIteration.advance_add|apply ArithmeticAdditionCancellation.extend_right]. Defined.
Definition increase G k m x (L:k<=m):derives G (Le (ArithmeticTowerFixedIteration.advance k x) (ArithmeticTowerFixedIteration.advance m x)).
Proof. eapply left_equality;[apply symmetry,ArithmeticTowerFixedIteration.advance_add|];eapply right_equality;[apply symmetry,ArithmeticTowerFixedIteration.advance_add|].
 apply ArithmeticAdditionOrder.right_monotone,ArithmeticNumeralDeductions.order;exact L. Defined.
Local Ltac walk:=first [apply ArithmeticOrderDeductions.reflexive|
 lazymatch goal with |-derives ?G (Le ?x (ArithmeticTowerFixedIteration.advance ?k ?p))=>apply (transitive G x p _);[walk|apply ordered]
 | |-derives ?G (Le ?x (Add ?p ?s))=>apply (transitive G x p _);[walk|apply ArithmeticAdditionCancellation.extend_right] end].
Local Ltac positions:=unfold ArithmeticSourceBinderSchedule.finish,ArithmeticSourceBinderSchedule.body_end,ArithmeticSourceBinderSchedule.body_from,ArithmeticSourceBinderSchedule.extend_to,ArithmeticSourceBinderSchedule.extend_from,ArithmeticSourceBinderSchedule.domain_end;walk.
Inductive position:=DomainEnd|ExtensionStart|ExtensionEnd|BodyStart|BodyEnd.
Definition coordinate k:=match k with DomainEnd=>ArithmeticSourceBinderSchedule.domain_end|ExtensionStart=>ArithmeticSourceBinderSchedule.extend_from|ExtensionEnd=>ArithmeticSourceBinderSchedule.extend_to|BodyStart=>ArithmeticSourceBinderSchedule.body_from|BodyEnd=>ArithmeticSourceBinderSchedule.body_end end.
Definition ordered_point k G i s:derives G (And (Le i (coordinate k i s)) (Le (coordinate k i s) (ArithmeticSourceBinderSchedule.finish i s))).
Proof. destruct k;cbn [coordinate];apply and_intro;positions. Defined.
Definition fill G e a b s (H:derives G (grant e a b s)):derives G (choices e (index a) s).
Proof.
 assert (B:derives G (begins e a)) by (get H);assert (E:derives G (ends e b)) by (get H).
 pose proof (ArithmeticSourceStageSelection.rows G e a B) as V.
 assert (F:derives G (Le (ArithmeticSourceBinderSchedule.finish (index a) s) (e 3))) by
  (apply (transitive G _ (index b) _);[get H|eapply and_left;eapply and_left;exact E]).
 assert (choose:forall k,derives G (ArithmeticSourceStageWitness.witness e (coordinate k (index a) s))).
 { intro k;pose proof (ordered_point k G (index a) s) as X;eapply (ArithmeticSourceStageWitness.select G e (index a) _ (digit a));[get H|get H|eapply and_left;exact X|
 eapply transitive;[eapply and_right;exact X|exact F]|eapply and_left;exact V|eapply and_right;exact V]. }
 unfold choices;apply and_intro;[exact (choose DomainEnd)|apply and_intro;[exact (choose ExtensionEnd)|apply and_intro;[exact (choose BodyEnd)|apply eq_reflexivity]]].

Defined.
Definition slice G e a b s c j r (SG:derives G (supplied e)) (K:derives G (room e)) (B:derives G (begins e a)) (E:derives G (ends e b))
 (Key:derives G (Eq (pair_term j (pair_term r s)) c)) (R:derives G (Le (numeral 32) r))
 (L:derives G (Le (Add (index a) c) (index b))):derives G (grant e a b s).
Proof. unfold grant;repeat (apply and_intro;[assumption|]);apply and_intro;[eapply ArithmeticSourceBinderSchedule.fits;[apply (ArithmeticSourceBinderSchedule.capacity _ _ _ _ _ Key R)|exact L]|apply eq_reflexivity]. Defined.
Lemma grant_rename e a b s f:rename_formula f (grant e a b s)=grant (acted f e) (moved f a) (moved f b) (rename_term f s).
Proof. unfold grant;cbn [formulas rename_formula];rewrite supplied_rename,room_rename,begins_rename,ends_rename.
 unfold ArithmeticSourceBinderSchedule.finish,ArithmeticSourceBinderSchedule.body_end,ArithmeticSourceBinderSchedule.body_from,ArithmeticSourceBinderSchedule.extend_to,ArithmeticSourceBinderSchedule.extend_from,ArithmeticSourceBinderSchedule.domain_end;rewrite ArithmeticTowerFixedIteration.advance_rename;cbn [rename_term];rewrite !ArithmeticTowerFixedIteration.advance_rename;reflexivity. Qed.
End ArithmeticSourceBinderLayout.
Print Assumptions ArithmeticSourceBinderLayout.fill.
Print Assumptions ArithmeticSourceBinderLayout.slice.
