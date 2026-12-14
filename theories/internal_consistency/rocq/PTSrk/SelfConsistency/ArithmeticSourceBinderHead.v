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
From PTSrk.SelfConsistency Require Import ArithmeticSourceCommonImages ArithmeticTypedSourceEqualityReadback ArithmeticReadbackConstructors ArithmeticNormalConstructors ArithmeticTypedSourceProductGrade ArithmeticTypedSourceBinderPackets ArithmeticTypedSourceLambda.
From PTSrk.SelfConsistency Require Import ArithmeticSourceBinderEquality.
From PTSrk.SelfConsistency Require Import ArithmeticSourceBinderBudget ArithmeticSourceCommonImages.
Module ArithmeticSourceBinderHead.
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

Import ArithmeticTypedSourceBinderPackets.ArithmeticTypedSourceBinderPackets.
Definition fields G P start n D t T u d i (N:derives G (Le (normal_bound P) start)) (H:derives G (ArithmeticTypedSourceImages.image P n D t T u d i)):
 derives G (ArithmeticTypedSourceLeafPackets.fits start [n;D;t;u;d;i]).
Proof.
 pose proof (ArithmeticTypedSourceImages.reading _ _ _ _ _ _ _ _ _ H) as R;pose proof (ArithmeticTypedSourceImages.typed _ _ _ _ _ _ _ _ _ H) as V;
 pose proof (ArithmeticTypedSourceImages.self _ _ _ _ _ _ _ _ _ H) as S.
 repeat (apply and_intro;[eapply transitive;[apply reflects;first [exact (field_bound _ _ _ _ _ 0 R)|exact (field_bound _ _ _ _ _ 1 V)|
 exact (field_bound _ _ _ _ _ 1 R)|exact (field_bound _ _ _ _ _ 3 R)|exact (field_bound _ _ _ _ _ 2 R)|exact (field_bound _ _ _ _ _ 2 S)]|exact N]|]);apply eq_reflexivity.
Defined.
Definition natural_fields G P start g v (B:derives G (Le (syntax_bound P) start)) (N:derives G (nat_value P g v)):
 derives G (ArithmeticTypedSourceLeafPackets.fits start [g;v]).
Proof. apply and_intro;[|apply and_intro;[|apply eq_reflexivity]]. all:eapply transitive;[apply reflects;first [exact (field_bound _ _ _ _ _ 0 N)|exact (field_bound _ _ _ _ _ 1 N)]|exact B]. Defined.
Definition point_up G P Q n D t A u S d i a j g v (I:derives G (ArithmeticTypedSourceTransfer.includes P Q))
 (H:derives G (ArithmeticTypedSourceImages.point P n D t A u S d i a j g v)):derives G (ArithmeticTypedSourceImages.point Q n D t A u S d i a j g v).
Proof. apply and_intro;[eapply (ArithmeticTypedSourceTransfer.numeric _ _ _ Natural);[exact I|eapply and_left;exact H]|apply and_intro];
 eapply ArithmeticTypedSourceImages.image_up;[exact I|eapply ArithmeticTypedSourceImages.subject;exact H|exact I|eapply ArithmeticTypedSourceImages.classifier;exact H]. Defined.
Definition equal_up G P Q n D x y A w (I:derives G (ArithmeticTypedSourceTransfer.includes P Q))
 (H:derives G (ArithmeticSourceEqualityPackets.equality_point P n D x y A w)):derives G (ArithmeticSourceEqualityPackets.equality_point Q n D x y A w).
Proof. apply and_intro;[eapply point_up;[exact I|eapply and_left;exact H]|eapply ArithmeticTypedSourceImages.image_up;[exact I|eapply and_right;exact H]]. Defined.
Local Ltac get H:=first [exact (and_left _ _ _ H)|let K:=constr:(and_right _ _ _ H) in get K].
Local Ltac look:=match goal with H:derives _ (ArithmeticTypedSourceLeafPackets.fits _ _) |- _=>solve [eapply ArithmeticTypedSourceLeafPackets.field;[exact H|repeat first [apply ArithmeticTypedSourceLeafPackets.first|apply ArithmeticTypedSourceLeafPackets.later]]] end.
Local Ltac collect:=repeat (apply and_intro;[look|]);apply eq_reflexivity.
Definition product G P Q start L n D A A' B B' U V da ia ea ja db ib eb jb a av b bv c cv
 (M:derives G (conditions Q)) (I:derives G (ArithmeticTypedSourceTransfer.includes P Q)) (WF:derives G (ArithmeticTypedSourceLeafPackets.wf P n D))
 (HA:derives G (ArithmeticTypedSourceImages.pair P n D A A' U da ia ea ja a av)) (HB:derives G (ArithmeticTypedSourceImages.pair P (Succ n) (ext D U) B B' V db ib eb jb b bv))
 (NC:derives G (nat_value P c cv)) (MX:derives G (fact (syntax_table P) (Succ (syntax_bound P)) Maximum [Succ av;bv;cv]))
 (B0:derives G (Le (syntax_bound P) start)) (N0:derives G (Le (normal_bound P) start))
 (S1:derives G (Le L (syntax_bound Q))) (N1:derives G (Le L (normal_bound Q))) (Cost:derives G (Le (ArithmeticTermTowerBounds.iterate 256 start) L)):
 derives G (ArithmeticSourceEqualityPackets.equality Q n D (pi A B) (pi A' B') (sort c)).
Proof.
 pose proof (fields _ _ _ _ _ _ _ _ _ _ N0 (and_left _ _ _ (and_right _ _ _ HA))) as A0;
 pose proof (fields _ _ _ _ _ _ _ _ _ _ N0 (and_right _ _ _ (and_right _ _ _ HA))) as AR;
 pose proof (fields _ _ _ _ _ _ _ _ _ _ N0 (and_left _ _ _ (and_right _ _ _ HB))) as B1;
 pose proof (fields _ _ _ _ _ _ _ _ _ _ N0 (and_right _ _ _ (and_right _ _ _ HB))) as BR;
 pose proof (natural_fields _ _ _ _ _ B0 NC) as C0.
 eapply ArithmeticSourceBinderEquality.product;[exact M|eapply (ArithmeticTypedSourceTransfer.auxiliary _ _ _ Wf);[exact I|exact WF]|eapply ArithmeticSourceCommonImages.transport;[exact I|exact HA]|
 eapply ArithmeticSourceCommonImages.transport;[exact I|exact HB]|eapply (ArithmeticTypedSourceTransfer.numeric _ _ _ Natural);[exact I|exact NC]|eapply (ArithmeticTypedSourceTransfer.numeric _ _ _ Maximum);[exact I|exact MX]|
 exact S1|exact N1|eapply (ArithmeticSourceBinderBudget.pi_paid G L start);[collect|exact Cost]].
Defined.
Definition abstraction G P Q start L n D A A' B t t' U V da ia ea ja db ib a av b bv w
 (M:derives G (conditions Q)) (I:derives G (ArithmeticTypedSourceTransfer.includes P Q))
 (HA:derives G (ArithmeticTypedSourceImages.pair P n D A A' U da ia ea ja a av)) (HB:derives G (ArithmeticTypedSourceImages.image P (Succ n) (ext D U) B (sort b) V db ib))
 (NB:derives G (nat_value P b bv)) (HT:derives G (ArithmeticSourceEqualityPackets.equality_point P (Succ n) (ext D U) t t' B w))
 (B0:derives G (Le (syntax_bound P) start)) (N0:derives G (Le (normal_bound P) start))
 (S1:derives G (Le L (syntax_bound Q))) (N1:derives G (Le L (normal_bound Q))) (Cost:derives G (Le (ArithmeticTermTowerBounds.iterate 256 start) L)):
 derives G (ArithmeticSourceEqualityPackets.equality Q n D (lam A t) (lam A' t') (pi A B)).
Proof.
 pose proof (fields _ _ _ _ _ _ _ _ _ _ N0 (and_left _ _ _ (and_right _ _ _ HA))) as AL;
 pose proof (fields _ _ _ _ _ _ _ _ _ _ N0 (and_right _ _ _ (and_right _ _ _ HA))) as AR;
 pose proof (fields _ _ _ _ _ _ _ _ _ _ N0 HB) as B1;
 pose proof (fields _ _ _ _ _ _ _ _ _ _ N0 (ArithmeticTypedSourceImages.subject _ _ _ _ _ _ _ _ _ _ _ _ _ _ (and_left _ _ _ HT))) as TL;
 pose proof (fields _ _ _ _ _ _ _ _ _ _ N0 (and_right _ _ _ HT)) as TR;
 pose proof (natural_fields _ _ _ _ _ B0 (and_left _ _ _ HA)) as AG;pose proof (natural_fields _ _ _ _ _ B0 NB) as BG.
 eapply ArithmeticSourceBinderEquality.abstraction;[exact M|eapply ArithmeticSourceCommonImages.transport;[exact I|exact HA]|eapply ArithmeticTypedSourceImages.image_up;[exact I|exact HB]|
 eapply (ArithmeticTypedSourceTransfer.numeric _ _ _ Natural);[exact I|exact NB]|eapply equal_up;[exact I|exact HT]|exact S1|exact N1|
 eapply (ArithmeticSourceBinderBudget.lam_paid G L start);[collect|exact Cost]].
Defined.
End ArithmeticSourceBinderHead.
Print Assumptions ArithmeticSourceBinderHead.product.
Print Assumptions ArithmeticSourceBinderHead.abstraction.
