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
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceProductRank ArithmeticTypedSourceNormalizationClosure ArithmeticTypedSourceApplicationReadback ArithmeticTypedSourceSubstituteReadback ArithmeticTypedSourceApplicationClosure.
From PTSrk.SelfConsistency Require Import ArithmeticPolynomialWorkerScope ArithmeticFusedDomainQuotation.
Module ArithmeticTypedSourceGradeCertificate.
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



Definition point P n D A K g v U d i:=And (Le v K) (And (nat_value P g v) (ArithmeticTypedSourceImages.image P n D A (sort g) U d i)).
Definition grade P n D A K:=ArithmeticBoundedQuantifierBlocks.exists_block 5 (ArithmeticTypedSourcePackets.bound P)
 (point (up_parameters 5 P) (up 5 n) (up 5 D) (up 5 A) (up 5 K) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)).
Lemma point_rename P n D A K g v U d i f:rename_formula f (point P n D A K g v U d i)=point (rename_parameters f P) (rename_term f n) (rename_term f D) (rename_term f A) (rename_term f K) (rename_term f g) (rename_term f v) (rename_term f U) (rename_term f d) (rename_term f i).
Proof. unfold point,nat_value,sort;cbn [rename_formula];rewrite fact_rename,ArithmeticTypedSourceImages.image_rename,ArithmeticArgumentPruning.unary_rename;reflexivity. Qed.
Lemma point_subst P n D A K g v U d i f:subst_formula f (point P n D A K g v U d i)=point (subst_parameters f P) (subst_term f n) (subst_term f D) (subst_term f A) (subst_term f K) (subst_term f g) (subst_term f v) (subst_term f U) (subst_term f d) (subst_term f i).
Proof. unfold point,nat_value,sort;cbn [subst_formula];rewrite fact_subst,ArithmeticTypedSourceImages.image_subst;reflexivity. Qed.
Lemma grade_rename P n D A K f:rename_formula f (grade P n D A K)=grade (rename_parameters f P) (rename_term f n) (rename_term f D) (rename_term f A) (rename_term f K).
Proof. unfold grade;rewrite block_rename,point_rename,!up_rename,up_parameters_rename;reflexivity. Qed.
Lemma grade_subst P n D A K s:subst_formula s (grade P n D A K)=grade (subst_parameters s P) (subst_term s n) (subst_term s D) (subst_term s A) (subst_term s K).
Proof. unfold grade;rewrite ArithmeticGroundHornSyntax.block_subst,point_subst,!lifted_up,up_parameters_subst;reflexivity. Qed.
Lemma grade_bounded P n D A K:bounded (grade P n D A K).
Proof. apply exists_bounded;unfold point,nat_value,ArithmeticTypedSourceImages.image;repeat first [apply fact_bounded|apply ArithmeticNormalizedFacts.fact_bounded|apply bounded_and|constructor]. Qed.
Definition pack G P n D A K g v U d i (L:derives G (Le v K)) (N:derives G (nat_value P g v)) (I:derives G (ArithmeticTypedSourceImages.image P n D A (sort g) U d i)):derives G (grade P n D A K).
Proof.
 pose proof (ArithmeticTypedSourceImages.reading _ _ _ _ _ _ _ _ _ I) as RD;pose proof (ArithmeticTypedSourceImages.self _ _ _ _ _ _ _ _ _ I) as RS.
 eapply (ArithmeticWitnessAssignments.witnesses _ 5 _ _ (fun k=>match k with 0=>i|1=>d|2=>U|3=>v|_=>g end)).
 - intros [|[|[|[|[|k]]]]] K0;try lia.
   + exact (read_bound _ _ _ _ _ _ 2 RS).
   + exact (read_bound _ _ _ _ _ _ 2 RD).
   + exact (read_bound _ _ _ _ _ _ 3 RD).
   + eapply transitive;[apply reflects;exact (field_bound _ _ _ _ _ 1 N)|apply extend_left].
   + eapply transitive;[apply reflects;exact (field_bound _ _ _ _ _ 0 N)|apply extend_left].
 - rewrite point_subst,!assign_up,parameters_assign;apply and_intro;[exact L|apply and_intro;assumption].
Defined.
Definition open_grade G P n D A K B (H:derives G (grade P n D A K))
 (C:forall J f g v U d i,ArithmeticSourceModelWitnesses.extends G J f->
 derives J (point (rename_parameters f P) (rename_term f n) (rename_term f D) (rename_term f A) (rename_term f K) g v U d i)->derives J (rename_formula f B)):derives G B.
Proof. eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact H];unfold raise;eapply (C _ (fun z=>5+z) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0));[apply ArithmeticSourceModelWitnesses.under_block|apply here]. Defined.
Definition transfer G P Q n D A K Z (M:derives G (ArithmeticTypedSourceTransfer.includes P Q)) (KZ:derives G (Le K Z)) (H:derives G (grade P n D A K)):derives G (grade Q n D A Z).
Proof. eapply open_grade;[exact H|];intros J f g v U d i m X;rewrite grade_rename.
 pose proof (m _ M) as MM;rewrite ArithmeticTypedSourceTransfer.includes_rename in MM.
 eapply pack;[eapply transitive;[eapply and_left;exact X|exact (m _ KZ)]|eapply (ArithmeticTypedSourceTransfer.numeric _ _ _ Natural);[exact MM|eapply and_left;eapply and_right;exact X]|eapply ArithmeticTypedSourceImages.image_up;[exact MM|do 2 eapply and_right;exact X]].
Defined.
Definition numeric G P n D E A g v U d i h l V r j (M:derives G (conditions P)) (AG:derives G (ArithmeticTypedSourcePrefixAgreement.agree P n D E))
 (N:derives G (nat_value P g v)) (T:derives G (ArithmeticTypedSourceImages.image P n D A (sort g) U d i))
 (N2:derives G (nat_value P h l)) (S:derives G (ArithmeticTypedSourceImages.image P n E A (sort h) V r j)):derives G (Eq v l).
Proof.
 pose proof (ArithmeticTypedSourcePackets.unique _ _ _ _ _ _ _ _ M (ArithmeticTypedSourceImages.reading _ _ _ _ _ _ _ _ _ S) (ArithmeticTypedSourceImages.reading _ _ _ _ _ _ _ _ _ T)) as E0.
 pose proof (ArithmeticSourceEqualityPackets.change_result _ _ _ _ _ _ _ _ _ _ E0 S) as RX.
 assert (GS:derives G (Eq g h)) by (eapply ArithmeticTreeDeductions.unary_injective;eapply ArithmeticTypedSourceContextTyping.unique;[exact M|exact AG|eapply ArithmeticTypedSourceImages.typed;exact T|eapply ArithmeticTypedSourceImages.typed;exact RX]).
 eapply ArithmeticNaturalFunctionality.natural_unique;[exact (original_model _ _ M)|eapply two_equal;[exact GS|apply eq_reflexivity|exact N]|exact N2].
Defined.
Definition bound_image G P n D E A K g v U d i (M:derives G (conditions P)) (AG:derives G (ArithmeticTypedSourcePrefixAgreement.agree P n D E))
 (N:derives G (nat_value P g v)) (T:derives G (ArithmeticTypedSourceImages.image P n D A (sort g) U d i))
 (H:derives G (grade P n E A K)):derives G (Le v K).
Proof. eapply open_grade;[exact H|];intros J f h l V r j m X;cbn [rename_formula].
 pose proof (m _ M) as MM;rewrite conditions_rename in MM. pose proof (m _ AG) as GG;rewrite ArithmeticTypedSourcePrefixAgreement.agree_rename in GG.
 pose proof (m _ N) as NN;unfold nat_value in NN;rewrite fact_rename in NN.
 pose proof (m _ T) as TT;rewrite ArithmeticTypedSourceImages.image_rename in TT;unfold sort in TT;rewrite ArithmeticArgumentPruning.unary_rename in TT.
 eapply left_equality;[apply symmetry;eapply numeric;[exact MM|exact GG|exact NN|exact TT|eapply and_left;eapply and_right;exact X|do 2 eapply and_right;exact X]|eapply and_left;exact X].
Defined.
Definition product G P (p w:nat->term) q E K (M:derives G (conditions P)) (AG:derives G (ArithmeticTypedSourcePrefixAgreement.agree P (p 0) (p 1) E))
 (D:derives G (ArithmeticTypedSourceApplicationCases.data P p q w)) (H:derives G (grade P (p 0) E (pi (p 6) (p 7)) K)):
 derives G (And (Le (Succ (w 15)) K) (Le (w 17) K)).
Proof. eapply open_grade;[exact H|];intros J f g v U d i m X;cbn [rename_formula rename_term].
 pose proof (m _ M) as MM;rewrite conditions_rename in MM. pose proof (m _ AG) as GG;rewrite ArithmeticTypedSourcePrefixAgreement.agree_rename in GG.
 pose proof (m _ D) as DD;rewrite ArithmeticTypedSourceApplicationCases.data_rename in DD;unfold pi in X;rewrite binary_rename in X.
 pose proof (ArithmeticTypedSourceProductRank.inherited _ _ (ArithmeticTypedSourceApplicationCases.act f p) (ArithmeticTypedSourceApplicationCases.act f w) q _ U g v d i MM GG DD (and_left _ _ _ (and_right _ _ _ X)) (and_right _ _ _ (and_right _ _ _ X))) as L.
 apply and_intro;eapply transitive;[eapply and_left;exact L|eapply and_left;exact X|eapply and_right;exact L|eapply and_left;exact X].
Defined.
Definition from_sorted G P n D A g v K (M:derives G (conditions P)) (N:derives G (nat_value P g v)) (L:derives G (Le v K)) (H:derives G (ArithmeticTypedSourceImages.packet P n D A (sort g))):derives G (grade P n D A K).
Proof.
 pose proof (push 8 (ArithmeticTypedSourcePackets.bound P) G _ M) as MM;unfold raise in MM;rewrite conditions_rename in MM.
 pose proof (push 8 (ArithmeticTypedSourcePackets.bound P) G _ N) as NN;unfold raise,nat_value in NN;rewrite fact_rename in NN.
 pose proof (push 8 (ArithmeticTypedSourcePackets.bound P) G _ L) as LL;unfold raise in LL;cbn [rename_formula] in LL.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact H];unfold raise;rewrite grade_rename.
 eapply pack;[apply under;exact LL|apply under;exact NN|].
 eapply (ArithmeticTypedSourceSuppliedBeta.at_sort _ _ _ _ _ _ Var);[apply under;exact MM|unfold sort,up;rewrite <-ArithmeticArgumentPruning.unary_rename;apply here].
Defined.
Definition zero_sort G P n D a K (M:derives G (conditions P)) (H:derives G (ArithmeticTypedSourceImages.packet P n D a (sort (nc 0))))
 (Z:derives G (nat_value P (nc 0) Zero)):derives G (grade P n D a K).
Proof. eapply from_sorted;[exact M|exact Z|apply ArithmeticOrderDeductions.zero|exact H]. Defined.
Definition quoted G Q B n D res T0 b bv K (M:derives G (conditions Q)) (N:derives G (nat_value Q b bv)) (K0:derives G (Le bv K))
 (R:derives G (ArithmeticTypedSourceApplicationReadback.readable Q n res T0)) (TY:derives G (typing Q n D T0 (sort b))) (NT:derives G (ArithmeticHereditaryNormalSyntax.normal Q n T0))
 (BS:derives G (Le (ArithmeticPolynomialWorkerScope.capacity B) (syntax_bound Q))) (BQ:derives G (Le (ArithmeticFusedDomainQuotation.capacity B) (normal_bound Q)))
 (BN:derives G (Le n B)) (BT:derives G (Le T0 B)):derives G (grade Q n D res K).
Proof.
 pose proof (ArithmeticTypedSourceNormalizationClosure.quote G Q B n T0 M BS BQ BN BT NT) as SELF.
 pose proof (ArithmeticTypedSourceNormalizationClosure.with_self G Q n D res (sort b) T0 R TY NT SELF) as O.
 pose proof (push 2 (ArithmeticTypedSourcePackets.bound Q) G _ K0) as KK;unfold raise in KK;cbn [rename_formula] in KK.
 pose proof (push 2 (ArithmeticTypedSourcePackets.bound Q) G _ N) as NN;unfold raise,nat_value in NN;rewrite fact_rename in NN.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact O];unfold raise;rewrite grade_rename.
 eapply pack;[apply under;exact KK|apply under;exact NN|unfold sort,up;rewrite <-ArithmeticArgumentPruning.unary_rename;apply here].
Defined.
End ArithmeticTypedSourceGradeCertificate.
Print Assumptions ArithmeticTypedSourceGradeCertificate.bound_image.
Print Assumptions ArithmeticTypedSourceGradeCertificate.product.
Print Assumptions ArithmeticTypedSourceGradeCertificate.quoted.
