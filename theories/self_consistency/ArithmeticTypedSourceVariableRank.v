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
Module ArithmeticTypedSourceVariableRank.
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

Definition tree_field G W R y j (M:derives G (model W R (Succ W))) (F:derives G (fact R (Succ W) Tree [y;j])):derives G (Le j y).
Proof. eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact (ArithmeticTypedSourceTreeViews.unpack_node G W R y j M F)].
 unfold raise;cbn [rename_formula];eapply right_equality;[eapply and_left;apply here|apply forget_successor,ArithmeticPairDeductions.left_bound]. Defined.
Definition coordinates G W R y k z C v n (M:derives G (model W R (Succ W))) (F:derives G (fact R (Succ W) Tree [y;form k z C v])) (N:derives G (fact R (Succ W) Natural [z;n])):
 derives G (And (Le n y) (Le C y)).
Proof.
 pose proof (tree_field G W R y _ M F) as J;pose proof (below G k z C v) as B.
 apply and_intro;[eapply transitive;[eapply ArithmeticNumericFiniteModel.natural_value_bound;[exact M|eapply and_left;exact N|eapply and_right;exact N]|eapply transitive;[eapply and_left;exact B|exact J]]|
 eapply transitive;[eapply and_left;eapply and_right;exact B|exact J]].
Defined.
Definition from_bundle G W R P k z C v y i (p w:nat->term) q
 (MR:derives G (model W R (Succ W))) (M:derives G (conditions P))
 (N:derives G (fact R (Succ W) Natural [z;p 0])) (C0:derives G (fact R (Succ W) Context [p 0;C])) (LK:derives G (fact R (Succ W) Lookup [C;i;p 6]))
 (Y:derives G (fact R (Succ W) Tree [y;form k z C v])) (WS:derives G (Le (ArithmeticTypedSourceCanonicalGrade.workspace y) W))
 (PX:derives G (ArithmeticTypedSourceImagePrefix.prefix W R P (p 0) C (p 1)))
 (H:derives G (ArithmeticTypedSourceApplicationCases.data P p q w)) (X:derives G (bundle W R P y (form k z C v))):derives G (Le (w 15) y).
Proof.
 pose proof (coordinates _ _ _ _ _ _ _ _ _ MR Y N) as K.
 eapply ArithmeticTypedSourceCanonicalUse.open_prefix;[exact X|];intros J f n D m NN PF;cbn [rename_formula].
 pose proof (m _ MR) as RR;rewrite model_rename in RR. pose proof (m _ M) as MM;rewrite conditions_rename in MM.
 pose proof (m _ N) as NV;rewrite fact_rename in NV;cbn [map] in NV.
 pose proof (m _ C0) as CC;rewrite fact_rename in CC;cbn [map] in CC.
 pose proof (m _ LK) as LL;rewrite fact_rename in LL;cbn [map] in LL.
 pose proof (m _ PX) as PP;rewrite ArithmeticTypedSourceImagePrefix.prefix_rename in PP.
 pose proof (m _ H) as HH;rewrite ArithmeticTypedSourceApplicationCases.data_rename in HH.
 pose proof (m _ WS) as SS;cbn [rename_formula] in SS.
 assert (CP:derives J (Le (ArithmeticTypedSourceCanonicalGrade.workspace (rename_term f y)) (rename_term f W))).
 { unfold ArithmeticTypedSourceCanonicalGrade.workspace,ArithmeticTypedSourceCanonicalGrade.compact,ArithmeticTypedSourceCanonicalGrade.query_limit in *.
 rewrite ArithmeticContextLookupModelSyntax.completion_limit_rename,ArithmeticFusedContextRecovery.capacity_rename,invoke_rename in SS;exact SS. }
 pose proof (reindex _ _ _ _ _ _ _ _ _ (ArithmeticNaturalFunctionality.natural_unique _ _ _ _ _ _ RR NN NV) PF) as FP.
 pose proof (m _ K) as BB;cbn [rename_formula] in BB.
 eapply (ArithmeticTypedSourceRankedPrefix.domain _ _ _ _ (ArithmeticTypedSourceApplicationCases.act f p) (ArithmeticTypedSourceApplicationCases.act f w) q);[exact MM|exact HH| |exact FP|exact LL].
 eapply ArithmeticTypedSourceCanonicalGrade.compact_agreement;[exact RR|exact MM|exact CC|eapply and_left;exact BB|eapply and_right;exact BB|exact CP|exact PP|eapply ArithmeticTypedSourceRankedPrefix.forget;exact FP].
Defined.
Definition bundle_up G W R P Q c k z C v (M:derives G (ArithmeticTypedSourceTransfer.includes P Q)) (J:derives G (fact R (Succ W) Tree [c;form k z C v]))
 (H:derives G (bundle W R P c (form k z C v))):derives G (bundle W R Q c (form k z C v)).
Proof. eapply ArithmeticTypedSourceCanonicalUse.open_prefix;[exact H|];intros J0 f n D m N PF;rewrite bundle_rename,form_rename.
 pose proof (m _ J) as JJ;rewrite fact_rename in JJ;cbn [map] in JJ;rewrite form_rename in JJ.
 pose proof (m _ M) as MM;rewrite ArithmeticTypedSourceTransfer.includes_rename in MM.
 eapply pack;[exact JJ|exact N|eapply ArithmeticTypedSourceRankedPrefix.transport;[exact MM|apply reflexive|exact PF]].
Defined.
Theorem variable_domain G e a b P y c k z C v i (p w:nat->term) q
 (MR:ArithmeticSourceTreeInduction.certificate G e) (M:derives G (conditions P))
 (N:derives G (fact (e 1) (Succ (e 0)) Natural [z;p 0])) (C0:derives G (fact (e 1) (Succ (e 0)) Context [p 0;C]))
 (LK:derives G (fact (e 1) (Succ (e 0)) Lookup [C;i;p 6]))
 (J:derives G (source e y (form k z C v))) (YC:derives G (Le y c)) (PR:derives G (eligible e c))
 (WS:derives G (Le (ArithmeticTermTowerBounds.iterate 177 c) (e 0)))
 (RM:derives G (room e)) (SG:derives G (supplied e)) (A:derives G (begins e a)) (B:derives G (ends e b))
 (L:derives G (Le (Add (index a) y) (index b)))
 (IN:derives G (ArithmeticTypedSourceTransfer.includes (at_model b) P))
 (PF:derives G (ArithmeticTypedSourceImagePrefix.prefix (e 0) (e 1) (at_model a) (p 0) C (p 1)))
 (H:derives G (ArithmeticTypedSourceApplicationCases.data P p q w)):derives G (Le (w 15) y).
Proof.
 eapply from_bundle;[exact MR|exact M|exact N|exact C0|exact LK|exact J| | |exact H|].
 - eapply transitive;[apply ArithmeticTypedSourceCanonicalGrade.workspace_tower|];eapply transitive;[apply ArithmeticTermTowerBounds.monotone;exact YC|exact WS].
 - eapply ArithmeticTypedSourceImageContext.prefix_up;[exact IN|];eapply ArithmeticTypedSourceImageContext.prefix_up;[|exact PF].
   eapply ArithmeticSourceStageSelection.between;[exact SG|exact A|exact B|eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact L]].
 - eapply bundle_up;[exact IN|exact J|].
   eapply ArithmeticTypedSourceCanonicalRules.reconstruct;[exact MR|exact RM|exact J|eapply ArithmeticSourceTreeInduction.restrict_before;[exact YC|exact PR]|exact SG|exact A|exact B|exact L].
Qed.
End ArithmeticTypedSourceVariableRank.
Print Assumptions ArithmeticTypedSourceVariableRank.variable_domain.
