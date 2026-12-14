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
Module ArithmeticTypedSourceCanonicalStep.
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
Definition source_fields e c d (p:nat->term):=And (source e c (cj (p 1) (ext (p 2) (p 3))))
 (And (fact (e 1) (Succ (e 0)) Natural [p 0;p 5]) (And (fact (e 1) (Succ (e 0)) Natural [p 1;Succ (p 5)])
 (And (fact (e 1) (Succ (e 0)) Natural [p 4;p 6]) (And (Le (p 4) c)
 (ArithmeticSourcePremiseInduction.child WTemplate e d (tj (p 0) (p 2) (p 3) (sort (p 4)))))))).
Lemma source_fields_rename e c d p f:rename_formula f (source_fields e c d p)=source_fields (acted f e) (rename_term f c) (rename_term f d) (acted f p).
Proof. unfold source_fields;cbn [rename_formula rename_term];rewrite source_rename,!fact_rename,child_rename,ArithmeticTypedSourceTreeViews.tj_rename;
 unfold cj,ext,sort;rewrite !ArithmeticArgumentPruning.unary_rename,!pair_rename,!binary_rename;reflexivity. Qed.
Definition reindex G c W R P n m C D (E:derives G (Eq n m)) (H:derives G (ArithmeticTypedSourceRankedPrefix.prefix c W R P n C D)):derives G (ArithmeticTypedSourceRankedPrefix.prefix c W R P m C D).
Proof. pose proof (eq_subst G n m (ArithmeticTypedSourceRankedPrefix.prefix (shift_term c) (shift_term W) (shift_term R) (rename_parameters S P) (Var 0) (shift_term C) (shift_term D))) as X.
 unfold inst in X;rewrite !ArithmeticTypedSourceRankedPrefix.prefix_subst,!instantiate_shift_term,!parameters_inst in X;exact (X E H). Defined.
Section Work.
Context {G e a b s u v w} (T:trip G e a b s u v w).
Definition to_extension:derives G (ArithmeticTypedSourceTransfer.includes (at_model u) (at_model v)).
Proof. eapply (ArithmeticSourceStageSelection.between G e (raised 256 u) v);[exact (ArithmeticSourceBinderTrip.segment T)|exact (ArithmeticSourceBinderTrip.domain_begin T)|eapply and_left;exact (ArithmeticSourceBinderTrip.extension_paid T)|].
 rewrite (ArithmeticSourceBinderPass.extension_step T);apply ArithmeticSourceBinderLayout.ordered. Defined.
Definition extend_final c n C D A U d i g gv (M:ArithmeticSourceTreeInduction.certificate G e)
 (P:derives G (ArithmeticTypedSourceRankedPrefix.prefix c (e 0) (e 1) (at_model w) n C D))
 (K:derives G (Le g c)) (NG:derives G (nat_value (at_model w) g gv))
 (HA:derives G (ArithmeticTypedSourceImages.image (at_model w) n D A (sort g) U d i)):
 derives G (ArithmeticTypedSourceRankedPrefix.prefix c (e 0) (e 1) (at_model b) (Succ n) (ext C A) (ext D U)).
Proof.
 pose proof (ArithmeticSourceBinderTrip.head_begin T) as HB;pose proof (and_right _ _ _ HB) as BG.
 pose proof (ArithmeticSourceBinderTrip.last T) as EB.
 pose (x:=digit (raised 256 w));pose proof (ArithmeticTypedSourceContextBudget.costs G x) as B.
 assert (H:derives G (Le (ArithmeticTermTowerBounds.iterate 185 x) (seed b))) by
 (eapply transitive;[apply (ArithmeticTermTowerBounds.height_monotone 185 256);lia|eapply transitive;[exact (ArithmeticSourceBinderTrip.queries T)|eapply and_right;exact EB]]).
 eapply (ArithmeticTypedSourceRankedContext.across_models G c (e 0) (e 1) (at_model w) (at_model b) x);
 [exact M|apply ArithmeticTypedSourceTransfer.joint;exact (conditions_at G e (raised 256 w) (and_left _ _ _ HB))|apply ArithmeticTypedSourceTransfer.joint;eapply conditions_at;eapply and_left;exact EB|get BG|get BG|get BG| | |exact P|exact K|exact NG|exact HA].
 - eapply transitive;[eapply and_left;exact B|eapply transitive;[exact H|apply ArithmeticTypedModelSyntax.syntax_cover]].
 - eapply transitive;[eapply and_right;exact B|eapply transitive;[exact H|apply ArithmeticTypedModelSyntax.normal_cover]].
Defined.
End Work.
Section Run.
Context {G e a b s u v w} (T:trip G e a b s u v w).
Definition run c y D p (M:ArithmeticSourceTreeInduction.certificate G e) (F:derives G (source_fields e c s p))
 (Y:derives G (Le y c)) (PF:derives G (ArithmeticTypedSourceRankedPrefix.prefix y (e 0) (e 1) (at_model u) (p 5) (p 2) D)):
 derives G (bundle (e 0) (e 1) (at_model b) c (cj (p 1) (ext (p 2) (p 3)))).
Proof.
 pose proof (and_left _ _ _ F) as J;pose proof (and_right _ _ _ F) as F1;pose proof (and_left _ _ _ F1) as NZ;pose proof (and_right _ _ _ F1) as F2.
 pose proof (and_left _ _ _ F2) as NN;pose proof (and_right _ _ _ F2) as F3;pose proof (and_left _ _ _ F3) as NG;pose proof (and_right _ _ _ F3) as F4.
 pose proof (and_left _ _ _ F4) as GC;pose proof (and_right _ _ _ F4) as CH.
 pose proof (ArithmeticTypedSourceRankedPrefix.transport _ _ _ _ _ _ _ _ _ _ (to_extension T) Y PF) as PV.
 pose proof (ArithmeticTypedSourceRankedPrefix.forget _ _ _ _ _ _ _ _ PV) as Plain.
 pose proof (ArithmeticSourceBinderPass.body T false (p 0) (p 2) (p 5) D (p 3) (p 3) (sort (p 4)) CH NZ Plain) as EH.
 pose proof (ArithmeticSourceStageUse.original _ e w Natural [p 4;p 6] M (ArithmeticSourceBinderTrip.body_paid T) NG) as NW.
 pose proof (ArithmeticTypedSourceRankedPrefix.transport _ _ _ _ _ _ _ _ _ _ (ArithmeticSourceBinderPass.in_body T) Y PF) as PW.
 eapply ArithmeticSourceCommonImages.observe;[apply (conditions_at _ e);do 2 eapply and_left;exact (ArithmeticSourceBinderTrip.body_paid T)|exact NW|exact EH|].
 intros X f U da ia ea ja m IM;rewrite bundle_rename,at_model_rename;unfold cj,ext;rewrite ArithmeticArgumentPruning.unary_rename,pair_rename,binary_rename;fold cj ext.
 pose proof (m _ J) as JJ;rewrite source_rename in JJ;unfold cj,ext in JJ;rewrite ArithmeticArgumentPruning.unary_rename,pair_rename,binary_rename in JJ.
 pose proof (m _ NN) as SN;rewrite fact_rename in SN;cbn [map rename_term] in SN.
 pose proof (m _ M) as MM;rewrite model_rename in MM.
 pose proof (m _ PW) as FF;rewrite ArithmeticTypedSourceRankedPrefix.prefix_rename,at_model_rename in FF.
 rewrite at_model_rename in IM;unfold sort in IM;rewrite ?ArithmeticArgumentPruning.unary_rename in IM.
 eapply (pack _ _ _ _ _ wf_case _ _ Zero);[exact JJ|exact SN|].
 eapply (extend_final (ArithmeticSourceBinderTrip.act G X f e a b s u v w m T));[exact MM|exact FF|exact (m _ GC)|eapply and_left;exact IM|eapply and_left;eapply and_right;exact IM].
Defined.
End Run.
End ArithmeticTypedSourceCanonicalStep.
Print Assumptions ArithmeticTypedSourceCanonicalStep.run.
