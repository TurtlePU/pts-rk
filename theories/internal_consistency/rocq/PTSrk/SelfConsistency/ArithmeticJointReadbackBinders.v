(** The two annotated binder branches of the joint induction. Actual
    clause views supply the recursive calls, map facts and component masses. *)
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
From PTSrk.SelfConsistency Require Import ArithmeticJointReadbackBinderInputs.
Module ArithmeticJointReadbackBinders.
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
Import ArithmeticJointReadbackBinderInputs.ArithmeticJointReadbackBinderInputs.
Definition from_components G P lam h r n k E F t u c d N U x y v z w l s a e mu p q wi wj D Q
 (HM:derives G (conditions P)) (IH:derives G (before (property P) h))
 (HB:derives G (Le (bound l w s) h))
 (HI:derives G (replacement P lam r n k E F (binary (tag (node lam)) t u) (binary (ArithmeticReadbackNodeCases.certificate_tag (node lam)) c d) (binary (tag (node lam)) N U) (binary (tag (node lam)) x y) (binary (tag (node lam)) v z) w l s a e))
 (HW:derives G (Le (Succ (Add wi wj)) w))
 (HS:derives G (Le (ArithmeticReadbackMassConstructors.binary_mass mu p q) s))
 (HZ:derives G (ArithmeticCertificateMassProgram.fact (carrier (mass_resource P)) (mass_table P)
 (atom (ArithmeticReadbackNodeCases.certificate_tag (node lam))) mu))
 (RT:derives G (read P ArithmeticNormalizedProgram.ReadN k t c N p))
 (RU:derives G (read P ArithmeticNormalizedProgram.ReadN (Succ k) u d U q))
 (WT:derives G (worked P ArithmeticWorkerWorkProgram.Replace [r;n;F;N;v] wi))
 (WU:derives G (worked P ArithmeticWorkerWorkProgram.Replace [r;Succ n;lifted Q;U;z] wj))
 (DT:derives G (raw P n E t x)) (DU:derives G (raw P (Succ n) (lifted D) u y))
 (MD:derives G (ArithmeticRawReplacementProgram.fact (raw_table P) (Succ (map_bound P)) ArithmeticRawReplacementProgram.Map [E;D]))
 (MQ:derives G (ArithmeticHereditaryFacts.fact (source_table P) (Succ (source_bound P)) ArithmeticHereditaryProgram.EnvShift [F;Q])) :
 derives G (result P n (binary (tag (node lam)) x y) (binary (tag (node lam)) v z) (bound l w s)).
Proof.
 pose proof (replacement_resources G P lam r n k E F (binary (tag (node lam)) t u) (binary (ArithmeticReadbackNodeCases.certificate_tag (node lam)) c d) (binary (tag (node lam)) N U) (binary (tag (node lam)) x y) (binary (tag (node lam)) v z) w l s a e HI) as HC.
 assert (WI:derives G (Le wi w)) by
 (eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|apply forget_successor;exact HW]).
 assert (WJ:derives G (Le wj w)) by
 (eapply transitive;[apply ArithmeticDigitBounds.extend_left|apply forget_successor;exact HW]).
 assert (PS:derives G (Le (Succ p) s)).
 { eapply transitive;[|exact HS].
   eapply transitive;[apply successor_monotone,ArithmeticAdditionCancellation.extend_right|apply ArithmeticReadbackMassConstructors.join_right]. }
 pose proof (ArithmeticJointReadbackReplacementExpansion.mass_tail G mu p q s HS) as QS.
 assert (EI:derives G (Le (Succ (bound l wi p)) (bound l w s))) by
 (apply forget_successor,two_edges,ArithmeticReadbackRecursionFuel.mass_child;
 [exact (common_log_floor G P l w s a e n k HC)|exact WI|exact PS]).
 assert (EJ:derives G (Le (Succ (bound l wj q)) (bound l w s))) by
 (apply forget_successor,two_edges,ArithmeticReadbackRecursionFuel.mass_child;
 [exact (common_log_floor G P l w s a e n k HC)|exact WJ|exact QS]).
 pose proof (first_child G P lam r n k E F t u c d N U x y v z w l s a e p wi
 HM HI WI (forget_successor G p s PS) RT WT DT) as IT.
 pose proof (second_child G P lam r n k E F t u c d N U x y v z w l s a e q wj D Q
 HM HI WJ (forget_successor G q s QS) EJ RU WU DU MD MQ) as IU.
 assert (OT:derives G (result P n x v (bound l wi p))) by
 (eapply prior_replacement;[exact IH|eapply transitive;[exact EI|exact HB]|exact IT]).
 assert (OU:derives G (result P (Succ n) y z (bound l wj q))) by
 (eapply prior_replacement;[exact IH|eapply transitive;[exact EJ|exact HB]|exact IU]).
 eapply node_result;[exact HM|exact HC|exact HW|exact HZ|exact HS|exact OT|exact OU| | |].
 - eapply transitive;[exact (target_context_bound G P l w s a e n k HC)|apply ArithmeticAdditionCancellation.extend_right].
 - exact (raw_bound G P l w s a e n k (binary (tag (node lam)) x y) HC (replacement_output_code G P lam r n k E F (binary (tag (node lam)) t u) (binary (ArithmeticReadbackNodeCases.certificate_tag (node lam)) c d) (binary (tag (node lam)) N U) (binary (tag (node lam)) x y) (binary (tag (node lam)) v z) w l s a e HI)).
 - eapply source_endpoint_bound;[exact HC|].
   apply reflects;exact (field_bound G (source_table P) (Succ (source_bound P)) (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.Replace)
   [r;n;F;binary (tag (node lam)) N U;binary (tag (node lam)) v z] 4 (replacement_source G P lam r n k E F (binary (tag (node lam)) t u) (binary (ArithmeticReadbackNodeCases.certificate_tag (node lam)) c d) (binary (tag (node lam)) N U) (binary (tag (node lam)) x y) (binary (tag (node lam)) v z) w l s a e HI)).
Defined.
End ArithmeticJointReadbackBinders.
Print Assumptions ArithmeticJointReadbackBinders.from_components.
