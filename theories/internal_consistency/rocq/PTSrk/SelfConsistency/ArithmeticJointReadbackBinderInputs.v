(** Derive the complete recursive replacement inputs for annotated binders.
    Child source facts are recovered from their actual counted-worker facts. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticReadbackNodeCases.
From PTSrk.SelfConsistency Require Import ArithmeticTermNodesRecovery.
From PTSrk.SelfConsistency Require Import ArithmeticMultiplicationOrder.
From PTSrk.SelfConsistency Require Import ArithmeticTermNodesProgram.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticCallBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticCertificateMassProgram ArithmeticReadbackMassCarrier ArithmeticReadbackMassQueries ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticWitnessAssignments ArithmeticBoundedBlockSubstitution.
From PTSrk.SelfConsistency Require Import ArithmeticReadbackSupportSyntax
 ArithmeticReadbackSupportEntry ArithmeticHornProofs ArithmeticEnvironmentScopeCases ArithmeticEnvironmentLookupViews
 ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning
 ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases
 ArithmeticRelativeHornArguments ArithmeticEnvironmentReadbackProgram.
From PTSrk.SelfConsistency Require Import ArithmeticEnvironmentLookupReconstruction
 ArithmeticHereditaryConstructors ArithmeticStructuralCallBounds ArithmeticCallSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticReadbackSupportProjection
 ArithmeticReadbackSupportEnvironment ArithmeticReadbackRecoveryBounds ArithmeticInductionSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticEnvironmentNodesSetup ArithmeticReplacementCodeSetup ArithmeticSubstitutionCodeSetup ArithmeticReadbackRawReserve ArithmeticWorkerWorkProgram ArithmeticWorkerWorkFacts ArithmeticRawReplacementProgram ArithmeticWeakTargetNodesSyntax ArithmeticTermNodesBounds ArithmeticUniformRawReplacement ArithmeticRecoveredRawWeak ArithmeticReadbackMassBudget ArithmeticReadbackMassDegree ArithmeticReadbackSupportAssembly ArithmeticReadbackMassResources ArithmeticNumericEnvelopes ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticBoundedTermNodes ArithmeticEnvironmentNodesProgram ArithmeticReadbackRecursionFuel.
From PTSrk.SelfConsistency Require Import ArithmeticJointReadbackSetup ArithmeticNaturalTotality ArithmeticReadbackFunctionSyntax ArithmeticEnvironmentCodeSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticTreeCodes ArithmeticBinaryConstructors.
From PTSrk.SelfConsistency Require Import ArithmeticJointReadbackData ArithmeticStrongInduction.
From PTSrk.SelfConsistency Require Import ArithmeticCertificateMassPositive ArithmeticNumericSlack ArithmeticExponentLaws ArithmeticReadbackMassConstructors ArithmeticReadbackMassLinear.
From PTSrk.SelfConsistency Require Import ArithmeticJointReadbackResources ArithmeticJointReadbackSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticPrefixRules.
From PTSrk.SelfConsistency Require Import ArithmeticJointReadbackRanges ArithmeticNormalizedInversion ArithmeticCertificateMassViews ArithmeticAdditionOrder ArithmeticProductComparison ArithmeticFactTransport ArithmeticTreeDeductions.
From PTSrk.SelfConsistency Require Import ArithmeticReadbackCountReserve ArithmeticReadbackStepReserve
 ArithmeticWeakTargetCodeSetup ArithmeticReadbackScopes ArithmeticReadbackScopeSyntax ArithmeticPairEnvelope
 ArithmeticCallEnvelope ArithmeticWeakTargetCodeEnvelope ArithmeticJointReadbackAtomic ArithmeticReplacementCodeBudget.
From PTSrk.SelfConsistency Require Import ArithmeticJointReadbackUpdates ArithmeticEnvironmentNodesMonotone
 ArithmeticUniformRawTransfer ArithmeticReplacementCodeEnvelope ArithmeticReplacementCodeSyntax
 ArithmeticReplacementCodeReserves ArithmeticShiftNodesSyntax ArithmeticReplacementNodesSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticJointReadbackRaw ArithmeticUniformRawWeak
 ArithmeticUniformRawWeakSyntax ArithmeticCountedModelSyntax ArithmeticNumeralDeductions ArithmeticCertificateMassBinaryView.
From PTSrk.SelfConsistency Require Import ArithmeticJointReadbackExpansion ArithmeticTermNodesViews
 ArithmeticScopeViews ArithmeticScopeConstructors ArithmeticRawExponentBudget ArithmeticReadbackMassLinear.
From PTSrk.SelfConsistency Require Import ArithmeticJointReadbackStructural ArithmeticJointReadbackReplacementExpansion.
From PTSrk.SelfConsistency Require Import ArithmeticEnvironmentNodesPreservation.
From PTSrk.SelfConsistency Require Import ArithmeticJointReadbackBinderResources ArithmeticJointReadbackBinderSupport ArithmeticJointReadbackBinderAssembly ArithmeticWorkerWorkSource ArithmeticWorkerWorkBounds ArithmeticHereditaryCarrier ArithmeticSharedEnvironmentAgreement.
Module ArithmeticJointReadbackBinderInputs.
Import ArithmeticPrefixRules.ArithmeticPrefixRules.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticReadbackMassCarrier.ArithmeticReadbackMassCarrier ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticWitnessAssignments.ArithmeticWitnessAssignments StructuralCodes.
Import ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax
 ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases
 ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticFactTransport.ArithmeticFactTransport
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning
 ArithmeticReadbackSupportSyntax.ArithmeticReadbackSupportSyntax.
Import ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax.
Import ArithmeticInductionSyntax.ArithmeticInductionSyntax.
Import ArithmeticJointReadbackSetup.ArithmeticJointReadbackSetup.
Import ArithmeticReadbackMassBudget.ArithmeticReadbackMassBudget ArithmeticReadbackMassDegree.ArithmeticReadbackMassDegree.
Import ArithmeticJointReadbackData.ArithmeticJointReadbackData.

Import ArithmeticJointReadbackResources.ArithmeticJointReadbackResources ArithmeticJointReadbackSyntax.ArithmeticJointReadbackSyntax.
Import ArithmeticJointReadbackRanges.ArithmeticJointReadbackRanges.

Import ArithmeticJointReadbackUpdates.ArithmeticJointReadbackUpdates.

Import ArithmeticJointReadbackRaw.ArithmeticJointReadbackRaw.

Import ArithmeticJointReadbackExpansion.ArithmeticJointReadbackExpansion.

Import ArithmeticJointReadbackStructural.ArithmeticJointReadbackStructural.

Import ArithmeticJointReadbackBinderResources.ArithmeticJointReadbackBinderResources.
Import ArithmeticJointReadbackBinderAssembly.ArithmeticJointReadbackBinderAssembly.
Lemma next_binder lam n : next (node lam) n=Succ n.
Proof. destruct lam;reflexivity. Qed.
Definition worker_source G P op xs w (HL:length xs=ArithmeticWorkerWorkBounds.arity op)
 (HM:derives G (conditions P)) (HF:derives G (worked P op xs w)) : derives G (source P op xs).
Proof. exact (ArithmeticWorkerWorkSource.source_fact G (work_bound P) (source_table P) (Succ (source_bound P))
 (work_table P) op xs w HL (work_model G P HM) HF). Defined.
Definition source_map G P E F (HM:derives G (conditions P))
 (HF:derives G (ArithmeticHereditaryFacts.fact (source_table P) (Succ (source_bound P)) ArithmeticHereditaryProgram.EnvShift [E;F])) :
 derives G (ArithmeticHereditaryFacts.fact (map_table P) (Succ (map_bound P)) ArithmeticHereditaryProgram.EnvShift [E;F]).
Proof.
 eapply ArithmeticHereditaryCarrier.two_model_fact;
 [exact (source_capacity G P HM)|apply reflexive|exact (original_model G P HM)|exact (original_model G P HM)|
 exact (source_model G P HM)|exact (environment_model G P HM)|exact HF].
Defined.
Definition mapped_raw G P E F (HM:derives G (conditions P))
 (HF:derives G (ArithmeticHereditaryFacts.fact (map_table P) (Succ (map_bound P)) ArithmeticHereditaryProgram.EnvShift [E;F])) :
 derives G (ArithmeticRawReplacementProgram.fact (raw_table P) (Succ (map_bound P)) ArithmeticRawReplacementProgram.Map [E;F]).
Proof. exact (ArithmeticSharedEnvironmentAgreement.map_preserved G true false (map_bound P) (syntax_table P)
 (Succ (syntax_bound P)) (map_table P) (raw_table P) E F (environment_model G P HM) (raw_model G P HM) HF). Defined.
Definition first_child G P lam r n k E F t u c d N U x y v z w l s a e p wi
 (HM:derives G (conditions P)) (HI:derives G (replacement P lam r n k E F (binary (tag (node lam)) t u) (binary (ArithmeticReadbackNodeCases.certificate_tag (node lam)) c d) (binary (tag (node lam)) N U) (binary (tag (node lam)) x y) (binary (tag (node lam)) v z) w l s a e))
 (HW:derives G (Le wi w)) (HP:derives G (Le p s))
 (HR:derives G (read P ArithmeticNormalizedProgram.ReadN k t c N p))
 (HF:derives G (worked P ArithmeticWorkerWorkProgram.Replace [r;n;F;N;v] wi))
 (HD:derives G (raw P n E t x)) :
 derives G (replacement P true r n k E F t c N x v wi l p a e).
Proof.
 pose proof (replacement_resources G P lam r n k E F (binary (tag (node lam)) t u) (binary (ArithmeticReadbackNodeCases.certificate_tag (node lam)) c d) (binary (tag (node lam)) N U) (binary (tag (node lam)) x y) (binary (tag (node lam)) v z) w l s a e HI) as HC.
 pose proof (ArithmeticScopeViews.node_children G (node lam) (syntax_bound P) (syntax_table P) k t u (original_model G P HM) (replacement_input_scope G P lam r n k E F (binary (tag (node lam)) t u) (binary (ArithmeticReadbackNodeCases.certificate_tag (node lam)) c d) (binary (tag (node lam)) N U) (binary (tag (node lam)) x y) (binary (tag (node lam)) v z) w l s a e HI)) as ST.
 pose proof (ArithmeticScopeViews.node_children G (node lam) (syntax_bound P) (syntax_table P) n x y (original_model G P HM) (replacement_output_scope G P lam r n k E F (binary (tag (node lam)) t u) (binary (ArithmeticReadbackNodeCases.certificate_tag (node lam)) c d) (binary (tag (node lam)) N U) (binary (tag (node lam)) x y) (binary (tag (node lam)) v z) w l s a e HI)) as SX.
 pose proof (count_children G P (node lam) a t u HM (replacement_input_count G P lam r n k E F (binary (tag (node lam)) t u) (binary (ArithmeticReadbackNodeCases.certificate_tag (node lam)) c d) (binary (tag (node lam)) N U) (binary (tag (node lam)) x y) (binary (tag (node lam)) v z) w l s a e HI)) as CT.
 pose proof (count_children G P (node lam) a x y HM (replacement_output_count G P lam r n k E F (binary (tag (node lam)) t u) (binary (ArithmeticReadbackNodeCases.certificate_tag (node lam)) c d) (binary (tag (node lam)) N U) (binary (tag (node lam)) x y) (binary (tag (node lam)) v z) w l s a e HI)) as CX.
 unfold replacement;apply and_intro.
 - exact (ArithmeticJointReadbackAtomic.common_smaller G P l w s a e n k wi p HC HW HP).
 - apply and_intro;[exact HR|].
   apply and_intro;[exact (worker_source G P ArithmeticWorkerWorkProgram.Replace [r;n;F;N;v] wi eq_refl HM HF)|].
   apply and_intro;[exact HF|].
   apply and_intro;[exact (replacement_environment G P lam r n k E F (binary (tag (node lam)) t u) (binary (ArithmeticReadbackNodeCases.certificate_tag (node lam)) c d) (binary (tag (node lam)) N U) (binary (tag (node lam)) x y) (binary (tag (node lam)) v z) w l s a e HI)|].
   apply and_intro;[exact (replacement_raw_scope G P lam r n k E F (binary (tag (node lam)) t u) (binary (ArithmeticReadbackNodeCases.certificate_tag (node lam)) c d) (binary (tag (node lam)) N U) (binary (tag (node lam)) x y) (binary (tag (node lam)) v z) w l s a e HI)|].
   apply and_intro;[exact (replacement_normal_scope G P lam r n k E F (binary (tag (node lam)) t u) (binary (ArithmeticReadbackNodeCases.certificate_tag (node lam)) c d) (binary (tag (node lam)) N U) (binary (tag (node lam)) x y) (binary (tag (node lam)) v z) w l s a e HI)|].
   apply and_intro;[exact HD|].
   apply and_intro;[exact (and_left _ _ _ ST)|].
   apply and_intro;[exact (and_left _ _ _ SX)|].
   apply and_intro;[exact (and_left _ _ _ CT)|].
   apply and_intro;[exact (and_left _ _ _ CX)|].
   apply and_intro;[exact (replacement_raw_list G P lam r n k E F (binary (tag (node lam)) t u) (binary (ArithmeticReadbackNodeCases.certificate_tag (node lam)) c d) (binary (tag (node lam)) N U) (binary (tag (node lam)) x y) (binary (tag (node lam)) v z) w l s a e HI)|].
   apply and_intro;[exact (replacement_normal_list G P lam r n k E F (binary (tag (node lam)) t u) (binary (ArithmeticReadbackNodeCases.certificate_tag (node lam)) c d) (binary (tag (node lam)) N U) (binary (tag (node lam)) x y) (binary (tag (node lam)) v z) w l s a e HI)|].
   apply and_intro;[exact (replacement_environment_code G P lam r n k E F (binary (tag (node lam)) t u) (binary (ArithmeticReadbackNodeCases.certificate_tag (node lam)) c d) (binary (tag (node lam)) N U) (binary (tag (node lam)) x y) (binary (tag (node lam)) v z) w l s a e HI)|].
   apply and_intro;[eapply ArithmeticRawExponentBudget.code_smaller;[apply forget_successor,first_bound|exact (replacement_input_code G P lam r n k E F (binary (tag (node lam)) t u) (binary (ArithmeticReadbackNodeCases.certificate_tag (node lam)) c d) (binary (tag (node lam)) N U) (binary (tag (node lam)) x y) (binary (tag (node lam)) v z) w l s a e HI)]|].
   apply and_intro;[eapply ArithmeticRawExponentBudget.code_smaller;[apply forget_successor,first_bound|exact (replacement_output_code G P lam r n k E F (binary (tag (node lam)) t u) (binary (ArithmeticReadbackNodeCases.certificate_tag (node lam)) c d) (binary (tag (node lam)) N U) (binary (tag (node lam)) x y) (binary (tag (node lam)) v z) w l s a e HI)]|apply eq_reflexivity].
Defined.
Definition second_child G P lam r n k E F t u c d N U x y v z w l s a e q wj D Q
 (HM:derives G (conditions P)) (HI:derives G (replacement P lam r n k E F (binary (tag (node lam)) t u) (binary (ArithmeticReadbackNodeCases.certificate_tag (node lam)) c d) (binary (tag (node lam)) N U) (binary (tag (node lam)) x y) (binary (tag (node lam)) v z) w l s a e))
 (HW:derives G (Le wj w)) (HP:derives G (Le q s))
 (HH:derives G (Le (Succ (bound l wj q)) (bound l w s)))
 (HR:derives G (read P ArithmeticNormalizedProgram.ReadN (Succ k) u d U q))
 (HF:derives G (worked P ArithmeticWorkerWorkProgram.Replace [r;Succ n;lifted Q;U;z] wj))
 (HD:derives G (raw P (Succ n) (lifted D) u y))
 (MD:derives G (ArithmeticRawReplacementProgram.fact (raw_table P) (Succ (map_bound P)) ArithmeticRawReplacementProgram.Map [E;D]))
 (MQ:derives G (ArithmeticHereditaryFacts.fact (source_table P) (Succ (source_bound P)) ArithmeticHereditaryProgram.EnvShift [F;Q])) :
 derives G (replacement P true r (Succ n) (Succ k) (lifted D) (lifted Q) u d U y z wj l q a (raw_exponent P a e)).
Proof.
 pose proof (replacement_resources G P lam r n k E F (binary (tag (node lam)) t u) (binary (ArithmeticReadbackNodeCases.certificate_tag (node lam)) c d) (binary (tag (node lam)) N U) (binary (tag (node lam)) x y) (binary (tag (node lam)) v z) w l s a e HI) as HC.
 pose proof (ArithmeticScopeViews.node_children G (node lam) (syntax_bound P) (syntax_table P) k t u (original_model G P HM) (replacement_input_scope G P lam r n k E F (binary (tag (node lam)) t u) (binary (ArithmeticReadbackNodeCases.certificate_tag (node lam)) c d) (binary (tag (node lam)) N U) (binary (tag (node lam)) x y) (binary (tag (node lam)) v z) w l s a e HI)) as ST.
 pose proof (ArithmeticScopeViews.node_children G (node lam) (syntax_bound P) (syntax_table P) n x y (original_model G P HM) (replacement_output_scope G P lam r n k E F (binary (tag (node lam)) t u) (binary (ArithmeticReadbackNodeCases.certificate_tag (node lam)) c d) (binary (tag (node lam)) N U) (binary (tag (node lam)) x y) (binary (tag (node lam)) v z) w l s a e HI)) as SX.
 rewrite next_binder in ST,SX.
 pose proof (count_children G P (node lam) a t u HM (replacement_input_count G P lam r n k E F (binary (tag (node lam)) t u) (binary (ArithmeticReadbackNodeCases.certificate_tag (node lam)) c d) (binary (tag (node lam)) N U) (binary (tag (node lam)) x y) (binary (tag (node lam)) v z) w l s a e HI)) as CT.
 pose proof (count_children G P (node lam) a x y HM (replacement_output_count G P lam r n k E F (binary (tag (node lam)) t u) (binary (ArithmeticReadbackNodeCases.certificate_tag (node lam)) c d) (binary (tag (node lam)) N U) (binary (tag (node lam)) x y) (binary (tag (node lam)) v z) w l s a e HI)) as CX.
 pose proof (source_map G P F Q HM MQ) as ML.
 assert (BF:derives G (Le F (source_bound P))) by
 (apply reflects;exact (field_bound G (source_table P) (Succ (source_bound P)) (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.EnvShift) [F;Q] 0 MQ)).
 assert (BQ:derives G (Le Q (source_bound P))) by
 (apply reflects;exact (field_bound G (source_table P) (Succ (source_bound P)) (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.EnvShift) [F;Q] 1 MQ)).
 assert (EF:derives G (ArithmeticPairEnvelope.envelope e F)) by
 (eapply small_envelope;[exact HC|eapply transitive;[exact BF|apply ArithmeticAdditionCancellation.extend_right]]).
 pose proof (lift_update G P l w s a e n k E D (bound l wj q) HM HC HH
 (replacement_raw_scope G P lam r n k E F (binary (tag (node lam)) t u) (binary (ArithmeticReadbackNodeCases.certificate_tag (node lam)) c d) (binary (tag (node lam)) N U) (binary (tag (node lam)) x y) (binary (tag (node lam)) v z) w l s a e HI) (replacement_raw_list G P lam r n k E F (binary (tag (node lam)) t u) (binary (ArithmeticReadbackNodeCases.certificate_tag (node lam)) c d) (binary (tag (node lam)) N U) (binary (tag (node lam)) x y) (binary (tag (node lam)) v z) w l s a e HI) MD (replacement_environment_code G P lam r n k E F (binary (tag (node lam)) t u) (binary (ArithmeticReadbackNodeCases.certificate_tag (node lam)) c d) (binary (tag (node lam)) N U) (binary (tag (node lam)) x y) (binary (tag (node lam)) v z) w l s a e HI)) as LD.
 pose proof (lift_update G P l w s a e n k F Q (bound l wj q) HM HC HH
 (replacement_normal_scope G P lam r n k E F (binary (tag (node lam)) t u) (binary (ArithmeticReadbackNodeCases.certificate_tag (node lam)) c d) (binary (tag (node lam)) N U) (binary (tag (node lam)) x y) (binary (tag (node lam)) v z) w l s a e HI) (replacement_normal_list G P lam r n k E F (binary (tag (node lam)) t u) (binary (ArithmeticReadbackNodeCases.certificate_tag (node lam)) c d) (binary (tag (node lam)) N U) (binary (tag (node lam)) x y) (binary (tag (node lam)) v z) w l s a e HI) (mapped_raw G P F Q HM ML) EF) as LQ.
 assert (BN:derives G (Le (Succ n) (context_limit P))) by
 (eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact (context_step G P n (bound l w s) (bound l wj q) (common_target_context G P l w s a e n k HC) HH)]).
 assert (EN:derives G (environment P (Succ n) (Succ k) (lifted D) (lifted Q) l)).
 { eapply ArithmeticJointReadbackBinderSupport.supported_lift;
   [exact HM|exact HC|exact (replacement_environment G P lam r n k E F (binary (tag (node lam)) t u) (binary (ArithmeticReadbackNodeCases.certificate_tag (node lam)) c d) (binary (tag (node lam)) N U) (binary (tag (node lam)) x y) (binary (tag (node lam)) v z) w l s a e HI)|exact MD|exact ML|exact BN| | |exact (lift_code G P a e (bound l wj q) n k D LD)|].
   - exact (raw_bound G P l w s a e n k E HC (replacement_environment_code G P lam r n k E F (binary (tag (node lam)) t u) (binary (ArithmeticReadbackNodeCases.certificate_tag (node lam)) c d) (binary (tag (node lam)) N U) (binary (tag (node lam)) x y) (binary (tag (node lam)) v z) w l s a e HI)).
   - exact (source_endpoint_bound G P l w s a e n k F HC BF).
   - exact (source_endpoint_bound G P l w s a e n k Q HC BQ). }
 unfold replacement;apply and_intro.
 - exact (lift_common G P l w s a e n k wj q D HC HW HP HH LD).
 - apply and_intro;[exact HR|].
   apply and_intro;[exact (worker_source G P ArithmeticWorkerWorkProgram.Replace [r;Succ n;lifted Q;U;z] wj eq_refl HM HF)|].
   apply and_intro;[exact HF|].
   apply and_intro;[exact EN|].
   apply and_intro;[exact (and_left _ _ _ (and_right _ _ _ LD))|].
   apply and_intro;[exact (and_left _ _ _ (and_right _ _ _ LQ))|].
   apply and_intro;[exact HD|].
   apply and_intro;[exact (and_right _ _ _ ST)|].
   apply and_intro;[exact (and_right _ _ _ SX)|].
   apply and_intro;[exact (and_right _ _ _ CT)|].
   apply and_intro;[exact (and_right _ _ _ CX)|].
   apply and_intro;[exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ LD)))|].
   apply and_intro;[exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ LQ)))|].
   apply and_intro;[exact (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ LD)))|].
   apply and_intro;[eapply ArithmeticCallEnvelope.enlarge;[apply ArithmeticReplacementCodeBudget.input_lower|eapply ArithmeticRawExponentBudget.code_smaller;[apply forget_successor,second_bound|exact (replacement_input_code G P lam r n k E F (binary (tag (node lam)) t u) (binary (ArithmeticReadbackNodeCases.certificate_tag (node lam)) c d) (binary (tag (node lam)) N U) (binary (tag (node lam)) x y) (binary (tag (node lam)) v z) w l s a e HI)]]|].
   apply and_intro;[eapply ArithmeticCallEnvelope.enlarge;[apply ArithmeticReplacementCodeBudget.input_lower|eapply ArithmeticRawExponentBudget.code_smaller;[apply forget_successor,second_bound|exact (replacement_output_code G P lam r n k E F (binary (tag (node lam)) t u) (binary (ArithmeticReadbackNodeCases.certificate_tag (node lam)) c d) (binary (tag (node lam)) N U) (binary (tag (node lam)) x y) (binary (tag (node lam)) v z) w l s a e HI)]]|apply eq_reflexivity].
Defined.
End ArithmeticJointReadbackBinderInputs.
Print Assumptions ArithmeticJointReadbackBinderInputs.first_child.
Print Assumptions ArithmeticJointReadbackBinderInputs.second_child.
