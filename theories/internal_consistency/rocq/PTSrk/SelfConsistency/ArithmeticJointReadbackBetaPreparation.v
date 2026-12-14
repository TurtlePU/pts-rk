(** Identity environments retain scope, exact entry counts and small-mass readbacks. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticSharedEnvironmentAgreement.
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
From PTSrk.SelfConsistency Require Import ArithmeticJointReadbackBinderResources ArithmeticReadbackSupportShiftSetup ArithmeticReadbackSupportShift ArithmeticReadbackSupportLift ArithmeticEnvironmentMapScope ArithmeticReadbackConstructors.
From PTSrk.SelfConsistency Require Import ArithmeticJointReadbackIdentitySyntax ArithmeticJointReadbackBinderSupport ArithmeticJointReadbackBinderInputs ArithmeticEnvironmentNodes.
From PTSrk.SelfConsistency Require Import ArithmeticJointReadbackIdentityValues ArithmeticJointReadbackIdentity ArithmeticScopedNodeWitness.
From PTSrk.SelfConsistency Require Import ArithmeticJointReadbackBetaEnvironment ArithmeticQuoteSlack ArithmeticRawSingleSubstitution ArithmeticHereditaryCarrier.
Module ArithmeticJointReadbackBetaPreparation.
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
Import ArithmeticJointReadbackIdentitySyntax.ArithmeticJointReadbackIdentitySyntax.
Import ArithmeticJointReadbackBetaEnvironment.ArithmeticJointReadbackBetaEnvironment.
Definition pushed_exponent P a e:=raw_exponent P a e.
Definition beta_exponent P a e:=raw_exponent P a (pushed_exponent P a e).
Definition common_six G P l w s a e n k (HC:derives G (common P l w s a e n k)) :
 derives G (Le (ArithmeticTreeCodes.numeral 6) e).
Proof.
 eapply transitive;[|exact (common_source_envelope G P l w s a e n k HC)].
 eapply transitive;[|apply ArithmeticNumericEnvelopes.ambient_lower].
 eapply transitive;[|apply ArithmeticDigitBounds.extend_left].
 apply ArithmeticNumeralDeductions.order;lia.
Defined.
Definition pushed_envelope G P l w s a e n k I u
 (HC:derives G (common P l w s a e n k))
 (HI:derives G (identity P n I)) (HU:derives G (ArithmeticPairEnvelope.envelope e u)) :
 derives G (ArithmeticPairEnvelope.envelope (pushed_exponent P a e) (binary GExtend I u)).
Proof.
 eapply ArithmeticCallEnvelope.enlarge;[apply pair_exponent,ArithmeticDigitBounds.positive|].
 apply ArithmeticPairEnvelope.pair_envelope.
 - eapply ArithmeticCallEnvelope.enlarge;[apply ArithmeticCallEnvelope.next_increases|].
   apply ArithmeticQuoteSlack.literal;[cbn;lia|exact (common_six G P l w s a e n k HC)].
 - apply ArithmeticPairEnvelope.pair_envelope;[|exact HU].
   eapply small_envelope;[exact HC|].
   eapply transitive;[exact (ArithmeticJointReadbackIdentityValues.field G P n I 1 HI)|apply ArithmeticAdditionCancellation.extend_right].
Defined.
Definition prepare G P l w s a e n I u d U q b wr sb
 (HM:derives G (conditions P)) (HC:derives G (common P l w s a e n n))
 (HW:derives G (Le (Succ wr) w)) (HB:derives G (Le sb s)) (HP:derives G (Le (Succ Zero) sb))
 (HI:derives G (identity P n I)) (HU:derives G (read P ArithmeticNormalizedProgram.ReadN n u d U q))
 (HQ:derives G (Le q (Exp l)))
 (SU:derives G (scope P n u)) (CU:derives G (counted P a u))
 (ST:derives G (scope P (Succ n) b)) (CT:derives G (counted P a b))
 (EU:derives G (ArithmeticPairEnvelope.envelope e u)) (ET:derives G (ArithmeticPairEnvelope.envelope e b))
 (BU:derives G (Le U (source_bound P)))
 (BF:derives G (Le (binary GExtend I U) (source_bound P))) : derives G
 (And (push_data P l a n I u U) (raw_certificate P a (pushed_exponent P a e) (bound l wr sb) n (binary GExtend I u) b)).
Proof.
 pose proof (ArithmeticReadbackRecursionFuel.work_child G l w wr s sb (common_log_floor G P l w s a e n n HC) HW HB HP) as GAP.
 pose proof (two_edges G (bound l wr sb) (bound l w s) GAP) as GAP2.
 assert (AS:derives G (Le (Exp a) (nodes P))) by
 (apply ArithmeticExponentLaws.monotone;exact (current_count G P l w s a e n n HC)).
 pose proof (ArithmeticReadbackStepReserve.advance G (rate P) (raw_cost P) (nodes P) (code_log P)
 e (Exp a) (bound l w s) (Succ (bound l wr sb)) (replacement_rate G P HM) AS GAP2 (common_code_reserve G P l w s a e n n HC)) as ER.
 assert (EB:derives G (Le (pushed_exponent P a e) (code_log P))) by
 (apply forget_successor;exact (ArithmeticReadbackRawReserve.current G (rate P) _ _ _ ER)).
 pose proof (pushed_envelope G P l w s a e n n I u HC HI EU) as EI.
 assert (BE:derives G (Le (binary GExtend I u) (Exp (code_log P)))) by
 (eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|eapply ArithmeticCallEnvelope.enlarge;[exact EB|exact EI]]).
 assert (BN1:derives G (Le (Add (Succ n) (Mul (Succ (bound l wr sb)) (nodes P))) (context_limit P))) by
 (exact (context_step G P n (bound l w s) (Succ (bound l wr sb)) (common_target_context G P l w s a e n n HC) GAP2)).
 assert (BN:derives G (Le (Succ n) (context_limit P))) by
 (eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact BN1]).
 assert (FN:derives G (Le (binary GExtend I U) (Exp (code_log P)))).
 { eapply transitive;[exact BF|].
   exact (ArithmeticJointReadbackIdentityValues.ready_code G P l a
   (ArithmeticJointReadbackIdentity.ready_common G P l w s a e n n HC (transitive _ _ _ _ HP HB))). }
 pose proof (ArithmeticJointReadbackBetaEnvironment.prepare G P l w s a e n n I u d U q HM HC (transitive _ _ _ _ HP HB) HI HU HQ SU CU BU BN BE FN) as PD.
 apply and_intro;[exact PD|].
 eapply raw_update;[exact HM| |exact BN1| |exact ER|apply reflexive|
 exact (and_left _ _ _ PD)|exact ST|exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ PD))))|exact CT|exact EI|].
 - eapply transitive;[apply ArithmeticAdditionOrder.left_monotone,successor_right,reflexive|exact BN1].
 - eapply transitive;[apply ArithmeticReadbackRawReserve.monotone;[apply reflexive|apply forget_successor;exact GAP2]|exact (common_count_reserve G P l w s a e n n HC)].
 - eapply ArithmeticCallEnvelope.enlarge;[apply ArithmeticReplacementCodeBudget.input_lower|exact ET].
Defined.
Definition original_substitution G P n I u b x
 (HM:derives G (conditions P)) (HI:derives G (identity P n I))
 (SB:derives G (scope P (Succ n) b)) (SU:derives G (scope P n u))
 (HR:derives G (raw P n (binary GExtend I u) b x))
 (BN:derives G (Le n (endpoint P))) (BB:derives G (Le b (endpoint P))) (BU:derives G (Le u (endpoint P))) :
 derives G (ArithmeticCheckerFacts.fact (syntax_table P) (Succ (syntax_bound P)) Substitute [Zero;u;b;x]).
Proof.
 eapply ArithmeticRawSingleSubstitution.single;
 [exact (original_model G P HM)|exact (raw_model G P HM)|exact (environment_model G P HM)| | |exact SB|exact SU|exact HR|exact BN|exact BB|exact BU].
 - eapply ArithmeticHereditaryCarrier.two_model_fact;
   [exact (source_capacity G P HM)|apply reflexive|exact (original_model G P HM)|exact (original_model G P HM)|exact (source_model G P HM)|exact (environment_model G P HM)|exact HI].
 - eapply transitive;[apply ArithmeticDigitBounds.extend_left|exact (weak_original_capacity G P HM)].
Defined.
End ArithmeticJointReadbackBetaPreparation.
Print Assumptions ArithmeticJointReadbackBetaPreparation.prepare.
Print Assumptions ArithmeticJointReadbackBetaPreparation.original_substitution.
