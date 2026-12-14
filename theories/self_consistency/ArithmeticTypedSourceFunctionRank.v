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
Module ArithmeticTypedSourceFunctionRank.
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


Definition compare G P (p w:nat->term) q E U V t v a av b bv
 (M:derives G (conditions P)) (AG:derives G (ArithmeticTypedSourcePrefixAgreement.agree P (p 0) (p 1) E)) (H:derives G (ArithmeticTypedSourceApplicationCases.data P p q w))
 (RA:derives G (read P (p 0) (p 6) t U)) (X:derives G (ArithmeticTypedSourceProductTyping.components P (p 0) E U V v a av b bv)):derives G (Le (Succ (w 15)) v).
Proof.
 pose proof (and_left _ _ _ H) as F;pose proof (and_left _ _ _ F) as RD;do 4 apply and_right in F.
 pose proof (ArithmeticTypedSourcePackets.unique _ _ _ _ _ _ _ _ M RA RD) as EQ.
 pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ X))) as MAX.
 assert (GO:derives G (Eq (w 14) a)).
 { eapply ArithmeticTreeDeductions.unary_injective;eapply ArithmeticTypedSourceContextTyping.unique;[exact M|exact AG|eapply and_left;do 5 eapply and_right;exact F|].
   eapply ArithmeticFactTransport.transport;[|eapply and_left;do 5 eapply and_right;exact X].
   split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[exact EQ|split;[apply eq_reflexivity|exact tt]]]]. }
 assert (VO:derives G (Eq av (w 15))).
 { eapply ArithmeticNaturalFunctionality.natural_unique;[exact (original_model _ _ M)|eapply and_left;exact X|eapply two_equal;[exact GO|apply eq_reflexivity|eapply and_left;exact F]]. }
 eapply left_equality;[apply successor;exact VO|];eapply and_left;eapply ArithmeticMaximumFunctionality.maximum_view;[exact (original_model _ _ M)|exact MAX].
Defined.
Definition from_parts G P (p w:nat->term) q E S U V da db g v mx si
 (M:derives G (conditions P)) (AG:derives G (ArithmeticTypedSourcePrefixAgreement.agree P (p 0) (p 1) E)) (H:derives G (ArithmeticTypedSourceApplicationCases.data P p q w))
 (N:derives G (nat_value P g v)) (Y:derives G (ArithmeticTypedSourceImages.image P (p 0) E (pi (p 6) (p 7)) (sort g) S mx si))
 (R:derives G (ArithmeticTypedSourceProductRead.parts P (p 0) (p 6) (p 7) S U V da db)):derives G (Le (Succ (w 15)) v).
Proof.
 pose proof (ArithmeticSourceEqualityPackets.change_result _ _ _ _ _ _ _ _ _ _ (symmetry _ _ _ (and_left _ _ _ R)) Y) as Z.
 pose proof (ArithmeticTypedSourceProductTyping.expose G P (p 0) E U V g v M (ArithmeticTypedSourceImages.normal_value _ _ _ _ _ _ _ _ _ Z) N (ArithmeticTypedSourceImages.typed _ _ _ _ _ _ _ _ _ Z)) as GR.
 pose proof (push 4 (ArithmeticTypedSourcePackets.bound P) G _ M) as MM;unfold raise in MM;rewrite conditions_rename in MM.
 pose proof (push 4 (ArithmeticTypedSourcePackets.bound P) G _ AG) as AA;unfold raise in AA;rewrite ArithmeticTypedSourcePrefixAgreement.agree_rename in AA.
 pose proof (push 4 (ArithmeticTypedSourcePackets.bound P) G _ H) as HH;unfold raise in HH;rewrite ArithmeticTypedSourceApplicationCases.data_rename in HH.
 pose proof (push 4 (ArithmeticTypedSourcePackets.bound P) G _ (and_left _ _ _ (and_right _ _ _ R))) as RD;unfold raise in RD;rewrite read_rename in RD.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact GR];unfold raise;cbn [rename_formula rename_term].
 eapply (compare _ _ (ArithmeticTypedSourceApplicationCases.lifts0 4 p) (ArithmeticTypedSourceApplicationCases.lifts0 4 w));[apply under;exact MM|apply under;exact AA|apply under;exact HH|apply under;exact RD|apply here].
Defined.
Definition sorted G P (p w:nat->term) q E S g v mx si
 (M:derives G (conditions P)) (AG:derives G (ArithmeticTypedSourcePrefixAgreement.agree P (p 0) (p 1) E)) (H:derives G (ArithmeticTypedSourceApplicationCases.data P p q w))
 (N:derives G (nat_value P g v)) (Y:derives G (ArithmeticTypedSourceImages.image P (p 0) E (pi (p 6) (p 7)) (sort g) S mx si)):derives G (Le (Succ (w 15)) v).
Proof.
 pose proof (push 4 (normal_bound P) G _ M) as MM;unfold raise in MM;rewrite conditions_rename in MM.
 pose proof (push 4 (normal_bound P) G _ AG) as AA;unfold raise in AA;rewrite ArithmeticTypedSourcePrefixAgreement.agree_rename in AA.
 pose proof (push 4 (normal_bound P) G _ H) as HH;unfold raise in HH;rewrite ArithmeticTypedSourceApplicationCases.data_rename in HH.
 pose proof (push 4 (normal_bound P) G _ N) as NN;unfold raise,nat_value in NN;rewrite fact_rename in NN.
 pose proof (push 4 (normal_bound P) G _ Y) as YY;unfold raise in YY;rewrite ArithmeticTypedSourceImages.image_rename in YY;unfold pi,sort in YY;rewrite binary_rename,ArithmeticArgumentPruning.unary_rename in YY.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|eapply ArithmeticTypedSourceProductRead.normal;[exact (normal_model _ _ M)|eapply ArithmeticTypedSourceImages.reading;exact Y]];unfold raise;cbn [rename_formula rename_term].
 eapply (from_parts _ _ (ArithmeticTypedSourceApplicationCases.lifts0 4 p) (ArithmeticTypedSourceApplicationCases.lifts0 4 w));[apply under;exact MM|apply under;exact AA|apply under;exact HH|apply under;exact NN|apply under;exact YY|apply here].
Defined.
Definition selected G W R P (p w:nat->term) q E C i K
 (M:derives G (conditions P)) (H:derives G (ArithmeticTypedSourceApplicationCases.data P p q w))
 (AG:derives G (ArithmeticTypedSourcePrefixAgreement.agree P (p 0) (p 1) E))
 (PF:derives G (ArithmeticTypedSourceRankedPrefix.prefix K W R P (p 0) C E))
 (LK:derives G (fact R (Succ W) Lookup [C;i;pi (p 6) (p 7)])):derives G (Le (Succ (w 15)) K).
Proof.
 pose proof (push 5 (ArithmeticTypedSourcePackets.bound P) G _ M) as MM;unfold raise in MM;rewrite conditions_rename in MM.
 pose proof (push 5 (ArithmeticTypedSourcePackets.bound P) G _ H) as HH;unfold raise in HH;rewrite ArithmeticTypedSourceApplicationCases.data_rename in HH.
 pose proof (push 5 (ArithmeticTypedSourcePackets.bound P) G _ AG) as AA;unfold raise in AA;rewrite ArithmeticTypedSourcePrefixAgreement.agree_rename in AA.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact (ArithmeticTypedSourceRankedPrefix.select_at _ _ _ _ _ _ _ _ _ _ PF LK)];unfold raise;cbn [rename_formula rename_term].
 match goal with |-derives (?F::?J) _=>pose proof (here J F) as D end.
 pose proof (and_left _ _ _ (and_right _ _ _ (and_left _ _ _ D))) as NG;pose proof (and_right _ _ _ (and_right _ _ _ (and_left _ _ _ D))) as IM.
 eapply transitive;[|eapply transitive;[eapply ArithmeticNumericFiniteModel.natural_value_bound;[apply original_model;apply under;exact MM|eapply and_left;exact NG|eapply and_right;exact NG]|eapply and_right;exact D]].
 eapply (sorted _ _ (ArithmeticTypedSourceApplicationCases.lifts0 5 p) (ArithmeticTypedSourceApplicationCases.lifts0 5 w));[apply under;exact MM|apply under;exact AA|apply under;exact HH|exact NG|].
 unfold pi,up in IM;rewrite binary_rename in IM;exact IM.
Defined.
Definition from_bundle G W R P k z C v y i (p w:nat->term) q
 (MR:derives G (model W R (Succ W))) (M:derives G (conditions P))
 (N:derives G (fact R (Succ W) Natural [z;p 0])) (C0:derives G (fact R (Succ W) Context [p 0;C])) (LK:derives G (fact R (Succ W) Lookup [C;i;pi (p 6) (p 7)]))
 (Y:derives G (fact R (Succ W) Tree [y;form k z C v])) (WS:derives G (Le (ArithmeticTypedSourceCanonicalGrade.workspace y) W))
 (PX:derives G (ArithmeticTypedSourceImagePrefix.prefix W R P (p 0) C (p 1)))
 (H:derives G (ArithmeticTypedSourceApplicationCases.data P p q w)) (X:derives G (bundle W R P y (form k z C v))):derives G (Le (Succ (w 15)) y).
Proof.
 pose proof (ArithmeticTypedSourceVariableRank.coordinates _ _ _ _ _ _ _ _ _ MR Y N) as K.
 eapply ArithmeticTypedSourceCanonicalUse.open_prefix;[exact X|];intros J f n D m NN PF;cbn [rename_formula].
 pose proof (m _ MR) as RR;rewrite model_rename in RR. pose proof (m _ M) as MM;rewrite conditions_rename in MM.
 pose proof (m _ N) as NV;rewrite fact_rename in NV;cbn [map] in NV.
 pose proof (m _ C0) as CC;rewrite fact_rename in CC;cbn [map] in CC.
 pose proof (m _ LK) as LL;rewrite fact_rename in LL;cbn [map] in LL;unfold pi in LL;rewrite binary_rename in LL.
 pose proof (m _ PX) as PP;rewrite ArithmeticTypedSourceImagePrefix.prefix_rename in PP.
 pose proof (m _ H) as HH;rewrite ArithmeticTypedSourceApplicationCases.data_rename in HH.
 pose proof (m _ WS) as SS;cbn [rename_formula] in SS.
 assert (CP:derives J (Le (ArithmeticTypedSourceCanonicalGrade.workspace (rename_term f y)) (rename_term f W))).
 { unfold ArithmeticTypedSourceCanonicalGrade.workspace,ArithmeticTypedSourceCanonicalGrade.compact,ArithmeticTypedSourceCanonicalGrade.query_limit in *.
 rewrite ArithmeticContextLookupModelSyntax.completion_limit_rename,ArithmeticFusedContextRecovery.capacity_rename,invoke_rename in SS;exact SS. }
 pose proof (reindex _ _ _ _ _ _ _ _ _ (ArithmeticNaturalFunctionality.natural_unique _ _ _ _ _ _ RR NN NV) PF) as FP.
 pose proof (m _ K) as BB;cbn [rename_formula] in BB.
 eapply (selected _ _ _ _ (ArithmeticTypedSourceApplicationCases.act f p) (ArithmeticTypedSourceApplicationCases.act f w) q);[exact MM|exact HH| |exact FP|exact LL].
 eapply ArithmeticTypedSourceCanonicalGrade.compact_agreement;[exact RR|exact MM|exact CC|eapply and_left;exact BB|eapply and_right;exact BB|exact CP|exact PP|eapply ArithmeticTypedSourceRankedPrefix.forget;exact FP].
Defined.
Theorem variable_function G e a b P y c k z C v i (p w:nat->term) q
 (MR:ArithmeticSourceTreeInduction.certificate G e) (M:derives G (conditions P))
 (N:derives G (fact (e 1) (Succ (e 0)) Natural [z;p 0])) (C0:derives G (fact (e 1) (Succ (e 0)) Context [p 0;C]))
 (LK:derives G (fact (e 1) (Succ (e 0)) Lookup [C;i;pi (p 6) (p 7)]))
 (J:derives G (source e y (form k z C v))) (YC:derives G (Le y c)) (PR:derives G (eligible e c))
 (WS:derives G (Le (ArithmeticTermTowerBounds.iterate 177 c) (e 0)))
 (RM:derives G (room e)) (SG:derives G (supplied e)) (A:derives G (begins e a)) (B:derives G (ends e b))
 (L:derives G (Le (Add (index a) y) (index b)))
 (IN:derives G (ArithmeticTypedSourceTransfer.includes (at_model b) P))
 (PF:derives G (ArithmeticTypedSourceImagePrefix.prefix (e 0) (e 1) (at_model a) (p 0) C (p 1)))
 (H:derives G (ArithmeticTypedSourceApplicationCases.data P p q w)):derives G (Le (Succ (w 15)) y).
Proof.
 eapply from_bundle;[exact MR|exact M|exact N|exact C0|exact LK|exact J| | |exact H|].
 - eapply transitive;[apply ArithmeticTypedSourceCanonicalGrade.workspace_tower|];eapply transitive;[apply ArithmeticTermTowerBounds.monotone;exact YC|exact WS].
 - eapply ArithmeticTypedSourceImageContext.prefix_up;[exact IN|];eapply ArithmeticTypedSourceImageContext.prefix_up;[|exact PF].
   eapply ArithmeticSourceStageSelection.between;[exact SG|exact A|exact B|eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact L]].
 - eapply ArithmeticTypedSourceVariableRank.bundle_up;[exact IN|exact J|].
   eapply ArithmeticTypedSourceCanonicalRules.reconstruct;[exact MR|exact RM|exact J|eapply ArithmeticSourceTreeInduction.restrict_before;[exact YC|exact PR]|exact SG|exact A|exact B|exact L].
Qed.
End ArithmeticTypedSourceFunctionRank.
Print Assumptions ArithmeticTypedSourceFunctionRank.variable_function.
