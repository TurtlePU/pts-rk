(** A sorted subderivation fixes the operational grade chosen by application
    in an arbitrary larger normalization model. *)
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
Module ArithmeticTypedSourceApplicationGrade.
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

Local Abbreviation fs:=(nat->term).
Definition domain_origin G P (p w:fs) q a S d i (M:derives G (conditions P))
 (H:derives G (ArithmeticTypedSourceApplicationCases.data P p q w))
 (O:derives G (ArithmeticTypedSourceImages.image P (p 0) (p 1) (p 6) (sort a) S d i)):
 derives G (Eq (w 14) a).
Proof.
 pose proof (and_left _ _ _ H) as V;pose proof (and_left _ _ _ V) as RD;do 4 apply and_right in V.
 assert (EQ:derives G (Eq S (w 10))) by
  (eapply ArithmeticTypedSourcePackets.unique;[exact M|eapply ArithmeticTypedSourceImages.reading;exact O|exact RD]).
 pose proof (ArithmeticSourceEqualityPackets.change_result _ _ _ _ _ _ _ _ _ _ EQ O) as N.
 eapply ArithmeticTypingFunctionality.grade_unique;[exact (original_model G P M)|exact (normal_model G P M)|eapply and_left;do 5 eapply and_right;exact V|eapply ArithmeticTypedSourceImages.typed;exact N].
Defined.
Definition bound G P (p w:fs) q a S d i (M:derives G (conditions P))
 (H:derives G (ArithmeticTypedSourceApplicationCases.data P p q w))
 (O:derives G (ArithmeticTypedSourceImages.image P (p 0) (p 1) (p 6) (sort a) S d i)):
 derives G (Le (w 15) a).
Proof.
 eapply right_equality;[exact (domain_origin G P p w q a S d i M H O)|].
 pose proof (and_left _ _ _ H) as V;do 4 apply and_right in V;apply and_left in V.
 eapply ArithmeticNumericFiniteModel.natural_value_bound;[exact (original_model G P M)|eapply and_left;exact V|eapply and_right;exact V].
Defined.
Definition from_packet G P (p w:fs) q a (M:derives G (conditions P))
 (H:derives G (ArithmeticTypedSourceApplicationCases.data P p q w))
 (O:derives G (ArithmeticTypedSourceImages.packet P (p 0) (p 1) (p 6) (sort a))):derives G (Le (w 15) a).
Proof.
 pose proof (push 8 (ArithmeticTypedSourcePackets.bound P) G _ M) as MM;unfold raise in MM;rewrite conditions_rename in MM.
 pose proof (push 8 (ArithmeticTypedSourcePackets.bound P) G _ H) as DD;unfold raise in DD;rewrite ArithmeticTypedSourceApplicationCases.data_rename in DD.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact O];unfold raise.
 eapply (bound _ _ (ArithmeticTypedSourceApplicationCases.lifts0 8 p) (ArithmeticTypedSourceApplicationCases.lifts0 8 w) q (up 8 a));[apply under;exact MM|apply under;exact DD|].
 eapply (ArithmeticTypedSourceSuppliedBeta.at_sort _ _ _ _ _ _ Var);[apply under;exact MM|].
 unfold sort,up;rewrite <-ArithmeticArgumentPruning.unary_rename;apply here.
Defined.
Definition from_subtree G (e:fs) first mid P c x d z C (p w:fs) q a
 (M:derives G (conditions P)) (H:derives G (ArithmeticTypedSourceApplicationCases.data P p q w))
 (COV:derives G (ArithmeticTypedSourceTransfer.includes (ArithmeticSourceLocations.at_model mid) P))
 (PR:derives G (before (property ArithmeticSourcePacketWindow.template e) c))
 (CX:derives G (Le (Succ x) c)) (DX:derives G (Le (Succ x) d))
 (TR:derives G (source e x (tj z C (p 6) (sort a))))
 (SG:derives G (ArithmeticSourceLocations.supplied e)) (FI:derives G (ArithmeticSourceLocations.begins e first))
 (MI:derives G (ArithmeticSourceLocations.ends e mid))
 (DIST:derives G (Le (Add (ArithmeticSourceLocations.index first) d) (ArithmeticSourceLocations.index mid)))
 (PX:derives G (And (fact (e 1) (Succ (e 0)) Natural [z;p 0]) (ArithmeticTypedSourceImagePrefix.prefix (e 0) (e 1) (ArithmeticSourceLocations.at_model first) (p 0) C (p 1))))
 (BN:derives G (Le (p 0) (e 2))) (BD:derives G (Le (p 1) (e 2))) : derives G (Le (w 15) a).
Proof.
 pose proof (prior G ArithmeticSourcePacketWindow.template e c x _ PR CX TR) as OLD.
 pose proof (install G ArithmeticSourcePacketWindow.template e d x _ DX TR OLD) as K.
 eapply from_packet;[exact M|exact H|].
 eapply ArithmeticTypedSourceImageContext.packet_up;[exact COV|].
 exact (ArithmeticSourceLocations.infer G false e first mid z C (p 6) (p 6) (sort a) d (p 0) (p 1) K SG FI MI DIST PX BN BD).
Defined.
End ArithmeticTypedSourceApplicationGrade.
Print Assumptions ArithmeticTypedSourceApplicationGrade.from_subtree.
