(** The actual masses returned by two replacements fit the application
    callback. The logarithm changes while all raw data bounds stay fixed. *)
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
Module ArithmeticJointReadbackCallback.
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
Definition callback_fuel G l w s wi wj wk m
 (HL:derives G (Le (ArithmeticTreeCodes.numeral 8) l))
 (HW:derives G (Le (Succ (Add (Add wi wj) wk)) w))
 (HMASS:derives G (Le m (bound l wi s))) (HP:derives G (Le (Succ Zero) m)) :
 derives G (Le (Succ (bound (child_log l wi wj) wk m)) (bound l w s)).
Proof.
 eapply transitive;[apply forget_successor,two_edges,ArithmeticReadbackRecursionFuel.callback_child;[exact HL|exact HMASS|exact HP]|].
 apply bound_monotone;[apply reflexive|exact HW|apply reflexive].
Defined.
Definition callback_common G P l w s a e n k wi wj wk m
 (HC:derives G (common P l w s a e n k))
 (HW:derives G (Le (Succ (Add (Add wi wj) wk)) w))
 (HMASS:derives G (Le m (bound l wi s))) (HP:derives G (Le (Succ Zero) m)) :
 derives G (common P (child_log l wi wj) wk m a e n n).
Proof.
 pose proof (callback_fuel G l w s wi wj wk m (common_log_floor G P l w s a e n k HC) HW HMASS HP) as SF.
 pose proof (forget_successor G _ _ SF) as BF.
 unfold common;apply and_intro.
 - eapply transitive;[exact (common_log_floor G P l w s a e n k HC)|apply child_log_lower].
 - apply and_intro;[exact (common_left G l wi wj s m (common_mass_ceiling G P l w s a e n k HC) HMASS)|].
   apply and_intro.
   + apply child_resource;eapply subcall_resource;[exact HW|exact (common_mass_resource_bound G P l w s a e n k HC)].
   + apply and_intro;[exact (common_count_floor G P l w s a e n k HC)|].
     apply and_intro;[exact (common_source_count G P l w s a e n k HC)|].
     apply and_intro;[exact (common_source_envelope G P l w s a e n k HC)|].
     apply and_intro.
     * eapply transitive;[apply ArithmeticReadbackRawReserve.monotone;[apply reflexive|exact BF]|exact (common_count_reserve G P l w s a e n k HC)].
     * apply and_intro.
       -- eapply transitive;[apply ArithmeticReadbackRawReserve.monotone;[apply reflexive|exact BF]|exact (common_code_reserve G P l w s a e n k HC)].
       -- assert (CN:derives G (Le (Add n (Mul (bound (child_log l wi wj) wk m) (nodes P))) (context_limit P))) by
          (eapply transitive;[apply ArithmeticAdditionOrder.right_monotone,ArithmeticProductComparison.left_monotone;exact BF|exact (common_target_context G P l w s a e n k HC)]).
          apply and_intro;[exact CN|apply and_intro;[exact CN|apply eq_reflexivity]].
Defined.
Definition callback_inputs G P r n k E F t u c d N U x y outv w l s a e wi wj wk cx cy vx vy sx sy
 (HM:derives G (conditions P)) (HI:derives G (replacement P false r n k E F (binary TApp t u) (binary TApp c d) (binary TApp N U) (binary TApp x y) outv w l s a e))
 (HW:derives G (Le (Succ (Add (Add wi wj) wk)) w))
 (HL:derives G (Le sx (bound l wi s))) (HR:derives G (Le sy (bound l wj s)))
 (RL:derives G (read P ArithmeticNormalizedProgram.ReadN n x cx vx sx))
 (RR:derives G (read P ArithmeticNormalizedProgram.ReadN n y cy vy sy))
 (WK:derives G (worked P ArithmeticWorkerWorkProgram.Apply [r;n;vx;vy;outv] wk)) :
 derives G (application P r n x cx vx y cy vy outv wk (child_log l wi wj) sx sy a e).
Proof.
 pose proof (replacement_resources G P false r n k E F (binary TApp t u) (binary TApp c d) (binary TApp N U) (binary TApp x y) outv w l s a e HI) as HC.
 unfold application;apply and_intro.
 - exact (callback_common G P l w s a e n k wi wj wk sx HC HW HL
   (read_positive G P ArithmeticNormalizedProgram.ReadN n x cx vx sx HM RL)).
 - apply and_intro;[exact RL|apply and_intro;[exact RR|]].
   apply and_intro;[exact (common_right G l wi wj s sy (common_mass_ceiling G P l w s a e n k HC) HR)|].
   apply and_intro;[exact (worker_source G P ArithmeticWorkerWorkProgram.Apply [r;n;vx;vy;outv] wk eq_refl HM WK)|].
   apply and_intro;[exact WK|].
   apply and_intro;[exact (replacement_output_scope G P false r n k E F (binary TApp t u) (binary TApp c d) (binary TApp N U) (binary TApp x y) outv w l s a e HI)|].
   apply and_intro;[exact (replacement_output_count G P false r n k E F (binary TApp t u) (binary TApp c d) (binary TApp N U) (binary TApp x y) outv w l s a e HI)|].
   apply and_intro;[exact (replacement_output_code G P false r n k E F (binary TApp t u) (binary TApp c d) (binary TApp N U) (binary TApp x y) outv w l s a e HI)|apply eq_reflexivity].
Defined.
Definition callback_values G P h r n k E F t u c d N U x y outv w l s a e wi wj wk cx cy vx vy sx sy
 (HM:derives G (conditions P)) (IH:derives G (before (property P) h))
 (HB:derives G (Le (bound l w s) h)) (HI:derives G (replacement P false r n k E F (binary TApp t u) (binary TApp c d) (binary TApp N U) (binary TApp x y) outv w l s a e))
 (HW:derives G (Le (Succ (Add (Add wi wj) wk)) w))
 (HL:derives G (Le sx (bound l wi s))) (HR:derives G (Le sy (bound l wj s)))
 (RL:derives G (read P ArithmeticNormalizedProgram.ReadN n x cx vx sx))
 (RR:derives G (read P ArithmeticNormalizedProgram.ReadN n y cy vy sy))
 (WK:derives G (worked P ArithmeticWorkerWorkProgram.Apply [r;n;vx;vy;outv] wk)) :
 derives G (result P n (binary TApp x y) outv (bound l w s)).
Proof.
 pose proof (replacement_resources G P false r n k E F (binary TApp t u) (binary TApp c d) (binary TApp N U) (binary TApp x y) outv w l s a e HI) as HC.
 pose proof (callback_inputs G P r n k E F t u c d N U x y outv w l s a e wi wj wk cx cy vx vy sx sy HM HI HW HL HR RL RR WK) as AI.
 assert (RS:derives G (result P n (binary TApp x y) outv (bound (child_log l wi wj) wk sx))).
 { eapply prior_application;[exact IH| |exact AI].
   eapply transitive;[|exact HB].
   exact (callback_fuel G l w s wi wj wk sx (common_log_floor G P l w s a e n k HC) HW HL
   (read_positive G P ArithmeticNormalizedProgram.ReadN n x cx vx sx HM RL)). }
 eapply result_enlarge;[exact HM|exact (output_mass G P l w s a e n k HC)| |exact RS].
 eapply transitive;[eapply application_bound;[exact HL|apply reflexive]|].
 apply bound_monotone;[apply reflexive|exact HW|apply reflexive].
Defined.
Definition callback_left G P h r n k E F t u c d N U x y outv w l s a e wi wj wk cx vx vy sx
 (HM:derives G (conditions P)) (IH:derives G (before (property P) h))
 (HB:derives G (Le (bound l w s) h)) (HI:derives G (replacement P false r n k E F (binary TApp t u) (binary TApp c d) (binary TApp N U) (binary TApp x y) outv w l s a e))
 (HW:derives G (Le (Succ (Add (Add wi wj) wk)) w))
 (HL:derives G (Le sx (bound l wi s)))
 (RL:derives G (read P ArithmeticNormalizedProgram.ReadN n x cx vx sx))
 (RIGHT:derives G (result P n y vy (bound l wj s)))
 (WK:derives G (worked P ArithmeticWorkerWorkProgram.Apply [r;n;vx;vy;outv] wk)) :
 derives G (result P n (binary TApp x y) outv (bound l w s)).
Proof.
 pose proof (push 2 (ArithmeticReadbackSupportSyntax.witness_limit (mass_resource P)) G _ HM) as PHM;unfold ArithmeticQuantifierBlocks.raise in PHM;rewrite conditions_rename in PHM;cbn [map rename_term] in PHM;try rewrite !binary_rename in PHM;try rewrite !bound_rename in PHM.
 pose proof (push 2 (ArithmeticReadbackSupportSyntax.witness_limit (mass_resource P)) G _ IH) as PIH;unfold ArithmeticQuantifierBlocks.raise in PIH;rewrite before_rename,property_rename in PIH;cbn [map rename_term] in PIH;try rewrite !binary_rename in PIH;try rewrite !bound_rename in PIH.
 pose proof (push 2 (ArithmeticReadbackSupportSyntax.witness_limit (mass_resource P)) G _ HB) as PHB;unfold ArithmeticQuantifierBlocks.raise in PHB;cbn [rename_formula] in PHB;cbn [map rename_term] in PHB;try rewrite !binary_rename in PHB;try rewrite !bound_rename in PHB.
 pose proof (push 2 (ArithmeticReadbackSupportSyntax.witness_limit (mass_resource P)) G _ HI) as PHI;unfold ArithmeticQuantifierBlocks.raise in PHI;rewrite replacement_rename in PHI;cbn [map rename_term] in PHI;try rewrite !binary_rename in PHI;try rewrite !bound_rename in PHI.
 pose proof (push 2 (ArithmeticReadbackSupportSyntax.witness_limit (mass_resource P)) G _ HW) as PHW;unfold ArithmeticQuantifierBlocks.raise in PHW;cbn [rename_formula rename_term] in PHW;cbn [map rename_term] in PHW;try rewrite !binary_rename in PHW;try rewrite !bound_rename in PHW.
 pose proof (push 2 (ArithmeticReadbackSupportSyntax.witness_limit (mass_resource P)) G _ HL) as PHL;unfold ArithmeticQuantifierBlocks.raise in PHL;cbn [rename_formula] in PHL;cbn [map rename_term] in PHL;try rewrite !binary_rename in PHL;try rewrite !bound_rename in PHL.
 pose proof (push 2 (ArithmeticReadbackSupportSyntax.witness_limit (mass_resource P)) G _ RL) as PRL;unfold ArithmeticQuantifierBlocks.raise in PRL;rewrite read_rename in PRL;cbn [map rename_term] in PRL;try rewrite !binary_rename in PRL;try rewrite !bound_rename in PRL.
 pose proof (push 2 (ArithmeticReadbackSupportSyntax.witness_limit (mass_resource P)) G _ WK) as PWK;unfold ArithmeticQuantifierBlocks.raise in PWK;rewrite worked_rename in PWK;cbn [map rename_term] in PWK;try rewrite !binary_rename in PWK;try rewrite !bound_rename in PWK.
 unfold result,ArithmeticReadbackSupportSyntax.certificate in RIGHT;
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact RIGHT].
 unfold ArithmeticQuantifierBlocks.raise;rewrite result_rename,bound_rename,binary_rename.
 eapply callback_values;[relax PHM|relax PIH|relax PHB|relax PHI|relax PHW|relax PHL|eapply and_left;apply here|relax PRL|eapply and_right;apply here|relax PWK].
Defined.
Definition callback_results G P h r n k E F t u c d N U x y outv w l s a e wi wj wk vx vy
 (HM:derives G (conditions P)) (IH:derives G (before (property P) h))
 (HB:derives G (Le (bound l w s) h)) (HI:derives G (replacement P false r n k E F (binary TApp t u) (binary TApp c d) (binary TApp N U) (binary TApp x y) outv w l s a e))
 (HW:derives G (Le (Succ (Add (Add wi wj) wk)) w))
 (LEFT:derives G (result P n x vx (bound l wi s)))
 (RIGHT:derives G (result P n y vy (bound l wj s)))
 (WK:derives G (worked P ArithmeticWorkerWorkProgram.Apply [r;n;vx;vy;outv] wk)) :
 derives G (result P n (binary TApp x y) outv (bound l w s)).
Proof.
 pose proof (push 2 (ArithmeticReadbackSupportSyntax.witness_limit (mass_resource P)) G _ HM) as PHM;unfold ArithmeticQuantifierBlocks.raise in PHM;rewrite conditions_rename in PHM;cbn [map rename_term] in PHM;try rewrite !binary_rename in PHM;try rewrite !bound_rename in PHM.
 pose proof (push 2 (ArithmeticReadbackSupportSyntax.witness_limit (mass_resource P)) G _ IH) as PIH;unfold ArithmeticQuantifierBlocks.raise in PIH;rewrite before_rename,property_rename in PIH;cbn [map rename_term] in PIH;try rewrite !binary_rename in PIH;try rewrite !bound_rename in PIH.
 pose proof (push 2 (ArithmeticReadbackSupportSyntax.witness_limit (mass_resource P)) G _ HB) as PHB;unfold ArithmeticQuantifierBlocks.raise in PHB;cbn [rename_formula] in PHB;cbn [map rename_term] in PHB;try rewrite !binary_rename in PHB;try rewrite !bound_rename in PHB.
 pose proof (push 2 (ArithmeticReadbackSupportSyntax.witness_limit (mass_resource P)) G _ HI) as PHI;unfold ArithmeticQuantifierBlocks.raise in PHI;rewrite replacement_rename in PHI;cbn [map rename_term] in PHI;try rewrite !binary_rename in PHI;try rewrite !bound_rename in PHI.
 pose proof (push 2 (ArithmeticReadbackSupportSyntax.witness_limit (mass_resource P)) G _ HW) as PHW;unfold ArithmeticQuantifierBlocks.raise in PHW;cbn [rename_formula rename_term] in PHW;cbn [map rename_term] in PHW;try rewrite !binary_rename in PHW;try rewrite !bound_rename in PHW.
 pose proof (push 2 (ArithmeticReadbackSupportSyntax.witness_limit (mass_resource P)) G _ RIGHT) as PRIGHT;unfold ArithmeticQuantifierBlocks.raise in PRIGHT;rewrite result_rename in PRIGHT;cbn [map rename_term] in PRIGHT;try rewrite !binary_rename in PRIGHT;try rewrite !bound_rename in PRIGHT.
 pose proof (push 2 (ArithmeticReadbackSupportSyntax.witness_limit (mass_resource P)) G _ WK) as PWK;unfold ArithmeticQuantifierBlocks.raise in PWK;rewrite worked_rename in PWK;cbn [map rename_term] in PWK;try rewrite !binary_rename in PWK;try rewrite !bound_rename in PWK.
 unfold result,ArithmeticReadbackSupportSyntax.certificate in LEFT;
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact LEFT].
 unfold ArithmeticQuantifierBlocks.raise;rewrite result_rename,bound_rename,binary_rename.
 eapply callback_left;[relax PHM|relax PIH|relax PHB|relax PHI|relax PHW|eapply and_left;apply here|eapply and_right;apply here|relax PRIGHT|relax PWK].
Defined.
End ArithmeticJointReadbackCallback.
Print Assumptions ArithmeticJointReadbackCallback.callback_common.
Print Assumptions ArithmeticJointReadbackCallback.callback_results.
