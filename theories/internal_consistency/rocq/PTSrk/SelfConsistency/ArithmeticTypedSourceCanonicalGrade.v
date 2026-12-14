(** The original checker determines normalized lookup and declaration grades across source prefixes. *)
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
Module ArithmeticTypedSourceCanonicalGrade.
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

Definition query_limit K:=invoke Context [K;K].
Definition compact K:=ArithmeticFusedContextRecovery.capacity (query_limit K).
Definition workspace K:=ArithmeticContextLookupModelSyntax.completion_limit (compact K).
Lemma workspace_subst K f:subst_term f (workspace K)=workspace (subst_term f K).
Proof. unfold workspace,compact,query_limit;rewrite ArithmeticContextLookupModelSyntax.completion_limit_subst,ArithmeticFusedContextRecovery.capacity_subst,invoke_subst;reflexivity. Qed.
Definition height:=ArithmeticTermTowerBounds.height (workspace (Var 0)).
Lemma height_exact:height=177.
Proof.
 unfold height,workspace,ArithmeticContextLookupModelSyntax.completion_limit,ArithmeticInterchangeCarrier.limit,
 ArithmeticContextLookupModelSyntax.offset_limit,ArithmeticOffsetShiftEnvelopes.limit,ArithmeticOffsetShiftEnvelopes.seed,
 ArithmeticShiftEnvelopes.exponent,ArithmeticSerializationBounds.limit,ArithmeticSerializationBounds.exponent,
 compact,ArithmeticFusedContextRecovery.capacity,ArithmeticScopePolynomialRecovery.capacity,ArithmeticScopeCarrier.scope_limit,query_limit.
 repeat first [rewrite ArithmeticCallTowerHeights.call_height|rewrite ArithmeticCallTowerHeights.level_height|rewrite ArithmeticCallTowerHeights.ambient_height|progress cbn [ArithmeticTermTowerBounds.height map fold_right]].
 reflexivity.
Qed.
Definition workspace_tower G K: derives G (Le (workspace K) (ArithmeticTermTowerBounds.iterate 177 K)).
Proof.
 pose proof (ArithmeticTermTowerBounds.expression_bound (workspace (Var 0)) G (fun _=>K) K (fun _=>reflexive G K)) as H.
 rewrite <-height_exact;rewrite workspace_subst in H;exact H.
Defined.
Definition compact_agreement G W R P n C D E K
 (MR:derives G (model W R (Succ W))) (M:derives G (conditions P))
 (C0:derives G (fact R (Succ W) Context [n;C])) (N:derives G (Le n K)) (BC:derives G (Le C K))
 (cap:derives G (Le (workspace K) W))
 (L:derives G (ArithmeticTypedSourceImagePrefix.prefix W R P n C D))
 (E0:derives G (ArithmeticTypedSourceImagePrefix.prefix W R P n C E)):derives G (ArithmeticTypedSourcePrefixAgreement.agree P n D E).
Proof.
 assert (QB:derives G (Le (invoke Context [n;C]) (query_limit K))) by
 (repeat first [apply reflexive|exact N|exact BC|apply pair_monotone]).
 pose proof (renaming _ _ S MR) as RN;rewrite model_rename in RN.
 pose proof (renaming _ _ S M) as MN;rewrite conditions_rename in MN.
 pose proof (renaming _ _ S C0) as CN;rewrite fact_rename in CN;cbn [map] in CN.
 pose proof (renaming _ _ S QB) as QN;cbn [rename_formula] in QN;rewrite invoke_rename in QN;cbn [map] in QN.
 pose proof (renaming _ _ S cap) as CP;cbn [rename_formula] in CP;unfold workspace in CP;rewrite ArithmeticContextLookupModelSyntax.completion_limit_rename in CP.
 pose proof (renaming _ _ S L) as LL;rewrite ArithmeticTypedSourceImagePrefix.prefix_rename in LL.
 pose proof (renaming _ _ S E0) as EE;rewrite ArithmeticTypedSourceImagePrefix.prefix_rename in EE.
 eapply ex_elim;[exact (ArithmeticOriginalModelExistence.exists_model G (compact K) (Succ (compact K)))|].
 unfold shift_formula;rewrite ArithmeticTypedSourcePrefixAgreement.agree_rename.
 eapply ArithmeticTypedSourcePrefixAgreement.from_prefixes;[eapply and_right;apply here|apply under;exact RN|apply under;exact CP|
 |apply under;exact MN|apply under;exact LL|apply under;exact EE].
 eapply ArithmeticFusedContextRecovery.recover;[apply under;exact RN|eapply and_right;apply here| |apply under;exact CN|apply under;exact QN].
 unfold shift_term,compact;rewrite ArithmeticFusedContextRecovery.capacity_rename;apply reflexive.
Defined.
Definition from_image G P (p w:nat->term) q E a S d i
 (M:derives G (conditions P)) (H:derives G (ArithmeticTypedSourceApplicationCases.data P p q w))
 (AG:derives G (ArithmeticTypedSourcePrefixAgreement.agree P (p 0) (p 1) E))
 (O:derives G (ArithmeticTypedSourceImages.image P (p 0) E (p 6) (sort a) S d i)):derives G (Le (w 15) a).
Proof.
 pose proof (and_left _ _ _ H) as V;pose proof (and_left _ _ _ V) as RD;do 4 apply and_right in V.
 assert (EQ:derives G (Eq S (w 10))) by
 (eapply ArithmeticTypedSourcePackets.unique;[exact M|eapply ArithmeticTypedSourceImages.reading;exact O|exact RD]).
 pose proof (ArithmeticSourceEqualityPackets.change_result _ _ _ _ _ _ _ _ _ _ EQ O) as O0.
 assert (EG:derives G (Eq (w 14) a)) by
 (eapply ArithmeticTreeDeductions.unary_injective;eapply ArithmeticTypedSourceContextTyping.unique;[exact M|exact AG|eapply and_left;do 5 eapply and_right;exact V|eapply ArithmeticTypedSourceImages.typed;exact O0]).
 eapply right_equality;[exact EG|].
 apply and_left in V;eapply ArithmeticNumericFiniteModel.natural_value_bound;[exact (original_model G P M)|eapply and_left;exact V|eapply and_right;exact V].
Defined.
End ArithmeticTypedSourceCanonicalGrade.
Print Assumptions ArithmeticTypedSourceCanonicalGrade.compact_agreement.
Print Assumptions ArithmeticTypedSourceCanonicalGrade.from_image.
Print Assumptions ArithmeticTypedSourceCanonicalGrade.workspace_tower.
