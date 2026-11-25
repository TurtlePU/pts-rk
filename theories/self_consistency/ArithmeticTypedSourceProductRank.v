(** A bounded source-tree invariant for reconstructing a graded auxiliary prefix on the supplied interval. *)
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
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceApplicationReserve ArithmeticTypedSourceApplicationDispatch ArithmeticTypedSourceApplicationCases
 ArithmeticTypedSourceSuppliedApplication ArithmeticTypedSourceWorkerTransfer ArithmeticTypedSourceImageContext
 ArithmeticSourceCommonImages ArithmeticTypedSingleSetup ArithmeticSourceLeafRules ArithmeticSourceStructuralRules.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceFunctionHeads ArithmeticTypedLiftSetup ArithmeticTypedSourceBinderPackets.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceGradeOrigins ArithmeticTypingFunctionality ArithmeticNumericFiniteModel ArithmeticTypedSourceSuppliedBeta ArithmeticRigidReadback.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourcePrefixAgreement ArithmeticTypedSourceContextTyping ArithmeticFusedContextRecovery ArithmeticContextLookupModelSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticCallTowerHeights ArithmeticInterchangeCarrier ArithmeticScopePolynomialRecovery ArithmeticOffsetShiftEnvelopes ArithmeticSerializationBounds ArithmeticShiftEnvelopes ArithmeticScopeCarrier.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceContextOrigin ArithmeticTypedSourceRankedPrefix ArithmeticSourceStageConstruction.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceCanonicalSyntax ArithmeticSourceStageUse ArithmeticSourceBinderPass ArithmeticSourceBinderLayout ArithmeticSourceBinderTrip ArithmeticSourceRootReserve.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceCanonicalUse ArithmeticTypedSourceRankedContext ArithmeticTypedSourceContextBudget ArithmeticSourceCommonImages ArithmeticSourceBinderTrip ArithmeticSourceStageUse ArithmeticSourceBinderPass ArithmeticSourceStageSelection.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceCanonicalStep.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceCanonicalRules ArithmeticTypedSourcePrefixAgreement ArithmeticTypedSourceCanonicalGrade ArithmeticTypedSourceApplicationCases.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceVariableRank ArithmeticTypedSourceProductRead ArithmeticTypedSourceProductTyping ArithmeticMaximumFunctionality ArithmeticTypedSourceContextTyping.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceBinderAgreement.
From PTSrk.SelfConsistency Require Import ArithmeticCallArguments.
Module ArithmeticTypedSourceProductRank.
Import ArithmeticTypedSourceBinderPackets.ArithmeticTypedSourceBinderPackets.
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


Import ArithmeticTypedSourceContextOrigin.ArithmeticTypedSourceContextOrigin.

Import ArithmeticTypedSourceCanonicalSyntax.ArithmeticTypedSourceCanonicalSyntax.
Local Abbreviation WTemplate := ArithmeticSourcePacketWindow.template.
Local Abbreviation template := ArithmeticTypedSourceCanonicalSyntax.template.

Import ArithmeticSourceLocations.ArithmeticSourceLocations ArithmeticSourceStageConstruction.ArithmeticSourceStageConstruction.
Local Abbreviation trip := ArithmeticSourceBinderTrip.trip.
Local Ltac get H:=first [exact (and_left _ _ _ H)|let X:=constr:(and_right _ _ _ H) in get X].

Import ArithmeticTypedSourceCanonicalStep.ArithmeticTypedSourceCanonicalStep.


Definition compare G P (p w:nat->term) q E U V t m v a av b bv
 (M:derives G (conditions P)) (AG:derives G (ArithmeticTypedSourcePrefixAgreement.agree P (p 0) (p 1) E)) (H:derives G (ArithmeticTypedSourceApplicationCases.data P p q w))
 (RA:derives G (read P (p 0) (p 6) t U)) (RB:derives G (read P (Succ (p 0)) (p 7) m V)) (X:derives G (ArithmeticTypedSourceProductTyping.components P (p 0) E U V v a av b bv)):derives G (Eq (w 7) v).
Proof.
 pose proof (and_left _ _ _ H) as F;pose proof (and_left _ _ _ F) as RD;pose proof (and_left _ _ _ (and_right _ _ _ F)) as RC;do 4 apply and_right in F.
 pose proof (ArithmeticTypedSourcePackets.unique _ _ _ _ _ _ _ _ M RA RD) as EQ.
 pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ X))) as MAX.
 assert (GO:derives G (Eq (w 14) a)).
 { eapply ArithmeticTreeDeductions.unary_injective;eapply ArithmeticTypedSourceContextTyping.unique;[exact M|exact AG|eapply and_left;do 5 eapply and_right;exact F|].
   eapply ArithmeticFactTransport.transport;[|eapply and_left;do 5 eapply and_right;exact X].
   split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[exact EQ|split;[apply eq_reflexivity|exact tt]]]]. }
 assert (VO:derives G (Eq av (w 15))).
 { eapply ArithmeticNaturalFunctionality.natural_unique;[exact (original_model _ _ M)|eapply and_left;exact X|eapply two_equal;[exact GO|apply eq_reflexivity|eapply and_left;exact F]]. }

 pose proof (ArithmeticTypedSourcePackets.unique _ _ _ _ _ _ _ _ M RB RC) as EV.
 assert (GB:derives G (Eq (w 16) b)).
 { eapply ArithmeticTreeDeductions.unary_injective;eapply ArithmeticTypedSourceContextTyping.unique;[exact M|eapply ArithmeticTypedSourceBinderAgreement.extend;[exact M|exact AG]|do 6 eapply and_right;exact F|].
   eapply ArithmeticFactTransport.transport;[|do 6 eapply and_right;exact X].
   split;[apply eq_reflexivity|split;[apply binary_equal;[apply eq_reflexivity|exact EQ]|split;[exact EV|split;[apply eq_reflexivity|exact tt]]]]. }
 assert (VB:derives G (Eq bv (w 17))).
 { eapply ArithmeticNaturalFunctionality.natural_unique;[exact (original_model _ _ M)|eapply and_left;eapply and_right;exact X|eapply two_equal;[exact GB|apply eq_reflexivity|eapply and_left;eapply and_right;exact F]]. }
 eapply ArithmeticMaximumFunctionality.maximum_unique;[exact (original_model _ _ M)|eapply and_left;do 2 eapply and_right;exact F|].
 eapply ArithmeticCallArguments.three_equal;[apply successor;exact VO|exact VB|apply eq_reflexivity|exact MAX].
Defined.
Definition from_parts G P (p w:nat->term) q E S U V da db g v mx si
 (M:derives G (conditions P)) (AG:derives G (ArithmeticTypedSourcePrefixAgreement.agree P (p 0) (p 1) E)) (H:derives G (ArithmeticTypedSourceApplicationCases.data P p q w))
 (N:derives G (nat_value P g v)) (Y:derives G (ArithmeticTypedSourceImages.image P (p 0) E (pi (p 6) (p 7)) (sort g) S mx si))
 (R:derives G (ArithmeticTypedSourceProductRead.parts P (p 0) (p 6) (p 7) S U V da db)):derives G (Eq (w 7) v).
Proof.
 pose proof (ArithmeticSourceEqualityPackets.change_result _ _ _ _ _ _ _ _ _ _ (symmetry _ _ _ (and_left _ _ _ R)) Y) as Z.
 pose proof (ArithmeticTypedSourceProductTyping.expose G P (p 0) E U V g v M (ArithmeticTypedSourceImages.normal_value _ _ _ _ _ _ _ _ _ Z) N (ArithmeticTypedSourceImages.typed _ _ _ _ _ _ _ _ _ Z)) as GR.
 pose proof (push 4 (ArithmeticTypedSourcePackets.bound P) G _ M) as MM;unfold raise in MM;rewrite conditions_rename in MM.
 pose proof (push 4 (ArithmeticTypedSourcePackets.bound P) G _ AG) as AA;unfold raise in AA;rewrite ArithmeticTypedSourcePrefixAgreement.agree_rename in AA.
 pose proof (push 4 (ArithmeticTypedSourcePackets.bound P) G _ H) as HH;unfold raise in HH;rewrite ArithmeticTypedSourceApplicationCases.data_rename in HH.
 pose proof (push 4 (ArithmeticTypedSourcePackets.bound P) G _ (and_left _ _ _ (and_right _ _ _ R))) as RD;unfold raise in RD;rewrite read_rename in RD.
 pose proof (push 4 (ArithmeticTypedSourcePackets.bound P) G _ (and_right _ _ _ (and_right _ _ _ R))) as RC;unfold raise in RC;rewrite read_rename in RC.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact GR];unfold raise;cbn [rename_formula rename_term].
 eapply (compare _ _ (ArithmeticTypedSourceApplicationCases.lifts0 4 p) (ArithmeticTypedSourceApplicationCases.lifts0 4 w));[apply under;exact MM|apply under;exact AA|apply under;exact HH|apply under;exact RD|apply under;exact RC|apply here].
Defined.
Definition sorted G P (p w:nat->term) q E S g v mx si
 (M:derives G (conditions P)) (AG:derives G (ArithmeticTypedSourcePrefixAgreement.agree P (p 0) (p 1) E)) (H:derives G (ArithmeticTypedSourceApplicationCases.data P p q w))
 (N:derives G (nat_value P g v)) (Y:derives G (ArithmeticTypedSourceImages.image P (p 0) E (pi (p 6) (p 7)) (sort g) S mx si)):derives G (Eq (w 7) v).
Proof.
 pose proof (push 4 (normal_bound P) G _ M) as MM;unfold raise in MM;rewrite conditions_rename in MM.
 pose proof (push 4 (normal_bound P) G _ AG) as AA;unfold raise in AA;rewrite ArithmeticTypedSourcePrefixAgreement.agree_rename in AA.
 pose proof (push 4 (normal_bound P) G _ H) as HH;unfold raise in HH;rewrite ArithmeticTypedSourceApplicationCases.data_rename in HH.
 pose proof (push 4 (normal_bound P) G _ N) as NN;unfold raise,nat_value in NN;rewrite fact_rename in NN.
 pose proof (push 4 (normal_bound P) G _ Y) as YY;unfold raise in YY;rewrite ArithmeticTypedSourceImages.image_rename in YY;unfold pi,sort in YY;rewrite binary_rename,ArithmeticArgumentPruning.unary_rename in YY.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|eapply ArithmeticTypedSourceProductRead.normal;[exact (normal_model _ _ M)|eapply ArithmeticTypedSourceImages.reading;exact Y]];unfold raise;cbn [rename_formula rename_term].
 eapply (from_parts _ _ (ArithmeticTypedSourceApplicationCases.lifts0 4 p) (ArithmeticTypedSourceApplicationCases.lifts0 4 w));[apply under;exact MM|apply under;exact AA|apply under;exact HH|apply under;exact NN|apply under;exact YY|apply here].
Defined.

Definition inherited G P (p w:nat->term) q E S g v mx si (M:derives G (conditions P))
 (AG:derives G (ArithmeticTypedSourcePrefixAgreement.agree P (p 0) (p 1) E)) (D:derives G (ArithmeticTypedSourceApplicationCases.data P p q w))
 (N:derives G (nat_value P g v)) (Y:derives G (ArithmeticTypedSourceImages.image P (p 0) E (pi (p 6) (p 7)) (sort g) S mx si)):
 derives G (And (Le (Succ (w 15)) v) (Le (w 17) v)).
Proof.
 pose proof (sorted G P p w q E S g v mx si M AG D N Y) as V;pose proof (ArithmeticTypedSourceGradeOrigins.application G P p q w M D) as B.
 apply and_intro;eapply right_equality;[exact V|eapply and_left;exact B|exact V|eapply and_right;exact B].
Defined.
End ArithmeticTypedSourceProductRank.
Print Assumptions ArithmeticTypedSourceProductRank.sorted.
Print Assumptions ArithmeticTypedSourceProductRank.inherited.
