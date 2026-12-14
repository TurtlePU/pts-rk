(** Fixed models for mass-supported environment shifting. Only actual
    models and numeric capacities are premises. The environment length is
    the bounded induction parameter; no finite support graph is introduced. *)
From Stdlib Require Import Lists.List Lia.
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
Module ArithmeticJointReadbackRanges.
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
Definition normal_range G P : derives G (Le (normal_bound P) (range P)).
Proof. unfold range;apply ArithmeticAdditionCancellation.extend_right. Defined.
Definition map_range G P : derives G (Le (map_bound P) (range P)).
Proof. unfold range;eapply transitive;[|apply ArithmeticDigitBounds.extend_left];apply ArithmeticAdditionCancellation.extend_right. Defined.
Definition work_range G P : derives G (Le (work_bound P) (range P)).
Proof. unfold range;eapply transitive;[|apply ArithmeticDigitBounds.extend_left];eapply transitive;[|apply ArithmeticDigitBounds.extend_left];apply ArithmeticAdditionCancellation.extend_right. Defined.
Definition source_range G P : derives G (Le (source_bound P) (range P)).
Proof. unfold range;eapply transitive;[|apply ArithmeticDigitBounds.extend_left];eapply transitive;[|apply ArithmeticDigitBounds.extend_left];eapply transitive;[|apply ArithmeticDigitBounds.extend_left];apply ArithmeticAdditionCancellation.extend_right. Defined.
Definition log_range G P : derives G (Le (mass_resource P) (range P)).
Proof. unfold range;eapply transitive;[|apply ArithmeticDigitBounds.extend_left];eapply transitive;[|apply ArithmeticDigitBounds.extend_left];eapply transitive;[|apply ArithmeticDigitBounds.extend_left];eapply transitive;[|apply ArithmeticDigitBounds.extend_left];apply ArithmeticAdditionCancellation.extend_right. Defined.
Definition mass_range G P : derives G (Le (mass_limit (mass_resource P)) (range P)).
Proof. unfold range;eapply transitive;[|apply ArithmeticDigitBounds.extend_left];eapply transitive;[|apply ArithmeticDigitBounds.extend_left];eapply transitive;[|apply ArithmeticDigitBounds.extend_left];eapply transitive;[|apply ArithmeticDigitBounds.extend_left];eapply transitive;[|apply ArithmeticDigitBounds.extend_left];apply ArithmeticAdditionCancellation.extend_right. Defined.
Definition count_range G P : derives G (Le (count_log P) (range P)).
Proof. unfold range;eapply transitive;[|apply ArithmeticDigitBounds.extend_left];eapply transitive;[|apply ArithmeticDigitBounds.extend_left];eapply transitive;[|apply ArithmeticDigitBounds.extend_left];eapply transitive;[|apply ArithmeticDigitBounds.extend_left];eapply transitive;[|apply ArithmeticDigitBounds.extend_left];eapply transitive;[|apply ArithmeticDigitBounds.extend_left];apply ArithmeticAdditionCancellation.extend_right. Defined.
Definition code_range G P : derives G (Le (code_log P) (range P)).
Proof. unfold range;eapply transitive;[|apply ArithmeticDigitBounds.extend_left];eapply transitive;[|apply ArithmeticDigitBounds.extend_left];eapply transitive;[|apply ArithmeticDigitBounds.extend_left];eapply transitive;[|apply ArithmeticDigitBounds.extend_left];eapply transitive;[|apply ArithmeticDigitBounds.extend_left];eapply transitive;[|apply ArithmeticDigitBounds.extend_left];eapply transitive;[|apply ArithmeticDigitBounds.extend_left];apply reflexive. Defined.
Definition replacement_range G P normal r n k E F t c N x v w l s a e (HI:derives G (replacement P normal r n k E F t c N x v w l s a e)) :
 forall i,i<15->derives G (Le (nth i [e;a;s;l;w;v;x;N;c;t;F;E;k;n;r] Zero) (range P)).
Proof.
 pose proof (replacement_resources G P normal r n k E F t c N x v w l s a e HI) as HC.
 pose proof (replacement_source G P normal r n k E F t c N x v w l s a e HI) as HF.
 pose proof (replacement_work G P normal r n k E F t c N x v w l s a e HI) as HW.
 pose proof (and_right _ _ _ (replacement_read G P normal r n k E F t c N x v w l s a e HI)) as HR.
 pose proof (replacement_raw G P normal r n k E F t c N x v w l s a e HI) as HX.
 intros [|[|[|[|[|[|[|[|[|[|[|[|[|[|[|i]]]]]]]]]]]]]]] Hi;try lia;cbn [nth].
 - eapply transitive;[|apply code_range]. exact (current_code G P l w s a e n k HC).
 - eapply transitive;[|apply count_range]. exact (current_count G P l w s a e n k HC).
 - eapply transitive;[|apply mass_range]. eapply transitive;[apply input_bound|exact (output_mass G P l w s a e n k HC)].
 - eapply transitive;[|apply log_range]. exact (log_bound G P l w s a e n k HC).
 - eapply transitive;[|apply work_range]. apply reflects;exact (field_bound G (work_table P) (Succ (work_bound P)) (ArithmeticWorkerWorkProgram.slot ArithmeticWorkerWorkProgram.Replace) [r;n;F;N;v;w] 5 HW).
 - eapply transitive;[|apply source_range]. apply reflects;exact (field_bound G (source_table P) (Succ (source_bound P)) (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.Replace) [r;n;F;N;v] 4 HF).
 - eapply transitive;[|apply map_range]. apply reflects;exact (field_bound G (raw_table P) (Succ (map_bound P)) (ArithmeticRawReplacementProgram.slot ArithmeticRawReplacementProgram.Replace) [n;E;t;x] 3 HX).
 - eapply transitive;[|apply source_range]. apply reflects;exact (field_bound G (source_table P) (Succ (source_bound P)) (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.Replace) [r;n;F;N;v] 3 HF).
 - eapply transitive;[|apply normal_range]. apply reflects;exact (field_bound G (normal_table P) (Succ (normal_bound P)) (ArithmeticNormalizedProgram.slot (ArithmeticReadbackFunctionSyntax.op normal)) [k;t;c;N] 2 HR).
 - eapply transitive;[|apply normal_range]. apply reflects;exact (field_bound G (normal_table P) (Succ (normal_bound P)) (ArithmeticNormalizedProgram.slot (ArithmeticReadbackFunctionSyntax.op normal)) [k;t;c;N] 1 HR).
 - eapply transitive;[|apply source_range]. apply reflects;exact (field_bound G (source_table P) (Succ (source_bound P)) (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.Replace) [r;n;F;N;v] 2 HF).
 - eapply transitive;[|apply map_range]. apply reflects;exact (field_bound G (raw_table P) (Succ (map_bound P)) (ArithmeticRawReplacementProgram.slot ArithmeticRawReplacementProgram.Replace) [n;E;t;x] 1 HX).
 - eapply transitive;[|apply normal_range]. apply reflects;exact (field_bound G (normal_table P) (Succ (normal_bound P)) (ArithmeticNormalizedProgram.slot (ArithmeticReadbackFunctionSyntax.op normal)) [k;t;c;N] 0 HR).
 - eapply transitive;[|apply source_range]. apply reflects;exact (field_bound G (source_table P) (Succ (source_bound P)) (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.Replace) [r;n;F;N;v] 1 HF).
 - eapply transitive;[|apply source_range]. apply reflects;exact (field_bound G (source_table P) (Succ (source_bound P)) (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.Replace) [r;n;F;N;v] 0 HF).
Defined.
Definition prior_replacement G P p normal r n k E F t c N x v w l s a e
 (HP:derives G (before (property P) p))
 (HB:derives G (Le (Succ (bound l w s)) p))
 (HI:derives G (replacement P normal r n k E F t c N x v w l s a e)) : derives G (result P n x v (bound l w s)).
Proof.
 pose proof (use_row G _ p (bound l w s) HP HB) as H;rewrite property_inst in H.
 eapply use_replace;[exact (replacement_range G P normal r n k E F t c N x v w l s a e HI)| |apply reflexive|exact HI].
 destruct normal;[eapply and_left|eapply and_left;eapply and_right];exact H.
Defined.
Definition application_range G P r n f c F u d U v w l s q a e (HI:derives G (application P r n f c F u d U v w l s q a e)) :
 forall i,i<15->derives G (Le (nth i [e;a;q;s;l;w;v;U;d;u;F;c;f;n;r] Zero) (range P)).
Proof.
 pose proof (application_resources G P r n f c F u d U v w l s q a e HI) as HC.
 pose proof (application_source G P r n f c F u d U v w l s q a e HI) as HF.
 pose proof (application_work G P r n f c F u d U v w l s q a e HI) as HW.
 pose proof (and_right _ _ _ (application_function G P r n f c F u d U v w l s q a e HI)) as HR.
 pose proof (and_right _ _ _ (application_argument G P r n f c F u d U v w l s q a e HI)) as HU.
 intros [|[|[|[|[|[|[|[|[|[|[|[|[|[|[|i]]]]]]]]]]]]]]] Hi;try lia;cbn [nth].
 - eapply transitive;[|apply code_range]. exact (current_code G P l w s a e n n HC).
 - eapply transitive;[|apply count_range]. exact (current_count G P l w s a e n n HC).
 - eapply transitive;[|apply mass_range]. eapply transitive;[exact (application_argument_mass G P r n f c F u d U v w l s q a e HI)|exact (input_mass G P l w s a e n n HC)].
 - eapply transitive;[|apply mass_range]. eapply transitive;[apply input_bound|exact (output_mass G P l w s a e n n HC)].
 - eapply transitive;[|apply log_range]. exact (log_bound G P l w s a e n n HC).
 - eapply transitive;[|apply work_range]. apply reflects;exact (field_bound G (work_table P) (Succ (work_bound P)) (ArithmeticWorkerWorkProgram.slot ArithmeticWorkerWorkProgram.Apply) [r;n;F;U;v;w] 5 HW).
 - eapply transitive;[|apply source_range]. apply reflects;exact (field_bound G (source_table P) (Succ (source_bound P)) (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.Apply) [r;n;F;U;v] 4 HF).
 - eapply transitive;[|apply source_range]. apply reflects;exact (field_bound G (source_table P) (Succ (source_bound P)) (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.Apply) [r;n;F;U;v] 3 HF).
 - eapply transitive;[|apply normal_range]. apply reflects;exact (field_bound G (normal_table P) (Succ (normal_bound P)) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.ReadN) [n;u;d;U] 2 HU).
 - eapply transitive;[|apply normal_range]. apply reflects;exact (field_bound G (normal_table P) (Succ (normal_bound P)) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.ReadN) [n;u;d;U] 1 HU).
 - eapply transitive;[|apply source_range]. apply reflects;exact (field_bound G (source_table P) (Succ (source_bound P)) (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.Apply) [r;n;F;U;v] 2 HF).
 - eapply transitive;[|apply normal_range]. apply reflects;exact (field_bound G (normal_table P) (Succ (normal_bound P)) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.ReadN) [n;f;c;F] 2 HR).
 - eapply transitive;[|apply normal_range]. apply reflects;exact (field_bound G (normal_table P) (Succ (normal_bound P)) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.ReadN) [n;f;c;F] 1 HR).
 - eapply transitive;[|apply source_range]. apply reflects;exact (field_bound G (source_table P) (Succ (source_bound P)) (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.Apply) [r;n;F;U;v] 1 HF).
 - eapply transitive;[|apply source_range]. apply reflects;exact (field_bound G (source_table P) (Succ (source_bound P)) (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.Apply) [r;n;F;U;v] 0 HF).
Defined.
Definition prior_application G P p r n f c F u d U v w l s q a e
 (HP:derives G (before (property P) p))
 (HB:derives G (Le (Succ (bound l w s)) p))
 (HI:derives G (application P r n f c F u d U v w l s q a e)) : derives G (result P n (binary TApp f u) v (bound l w s)).
Proof.
 pose proof (use_row G _ p (bound l w s) HP HB) as H;rewrite property_inst in H.
 eapply use_apply;[exact (application_range G P r n f c F u d U v w l s q a e HI)| |apply reflexive|exact HI].
 eapply and_right;eapply and_right;exact H.
Defined.
End ArithmeticJointReadbackRanges.
Print Assumptions ArithmeticJointReadbackRanges.prior_replacement.
Print Assumptions ArithmeticJointReadbackRanges.prior_application.
