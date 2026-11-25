(** Explicit elementary capacities for full readback recovery. Target
    original/normalized carriers depend only on endpoint and certificate bounds.
    Enlarging the source and its auxiliary count graph does not enter them. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticCallSyntax ArithmeticCallBounds ArithmeticCallCongruence ArithmeticFactTransport ArithmeticPairDeductions ArithmeticStructuralCallBounds ArithmeticTreeCodes ArithmeticNumeralDeductions ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticHornProofs ArithmeticClauseAssignments ArithmeticClauseInvariant ArithmeticHornInstanceSyntax ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticNormalizedConstruction ArithmeticReadbackShapeSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticShapeModelRecovery ArithmeticSubstitutionModelRecovery
 ArithmeticScopeModelRecovery ArithmeticScopeCarrier ArithmeticStrongInduction.
From PTSrk.SelfConsistency Require Import ArithmeticWeakTargetCodeSetup ArithmeticWeakTargetNodesSyntax
 ArithmeticTermNodesProgram ArithmeticSubstitutionCodeSetup ArithmeticReadbackRawReserve ArithmeticReadbackStepReserve
 ArithmeticRecoveredReadbackStep ArithmeticReadbackScopes ArithmeticReadbackScopeSyntax ArithmeticReadbackFunctionSyntax ArithmeticTermNodesRecovery ArithmeticAdditionCancellation.
From PTSrk.SelfConsistency Require Import ArithmeticWeakTargetModelRecovery ArithmeticDigitBounds.
From PTSrk.SelfConsistency Require Import ArithmeticReadbackRecoverySetup ArithmeticPairEnvelope
 ArithmeticCallEnvelope ArithmeticNaturalTotality ArithmeticTermNodesBounds ArithmeticExponentLaws.
From PTSrk.SelfConsistency Require Import ArithmeticReadbackRecoverySyntax ArithmeticRawExponentBudget
 ArithmeticAdditionOrder ArithmeticReadbackCountReserve ArithmeticBoundedTermNodes.
From PTSrk.SelfConsistency Require Import ArithmeticTermNodesBounds ArithmeticNumericEnvelopes
 ArithmeticNumericSlack ArithmeticShiftNodesSyntax ArithmeticReadbackRecoverySyntax.
From PTSrk.SelfConsistency Require Import ArithmeticReadbackRecoveryBounds ArithmeticReadbackModelRecovery.
From PTSrk.SelfConsistency Require Import ArithmeticReadbackRecoveryInitial ArithmeticTermNodesTotality
 ArithmeticTermNodesSyntax ArithmeticModelTelescope ArithmeticRelativeModelCarrier.
From PTSrk.SelfConsistency Require Import ArithmeticConstructedRawWeak ArithmeticRawWeakModelSyntax
 ArithmeticRawWeakSyntax ArithmeticRawReplacementTotalSetup ArithmeticRawReplacementTotalSyntax
 ArithmeticRawReplacementProgram ArithmeticRawInterchangeModelSyntax ArithmeticRawWeakSetup.
From PTSrk.SelfConsistency Require Import ArithmeticRecoveredRawWeak ArithmeticRawReplacementCarrier
 ArithmeticHereditaryCarrier ArithmeticHereditaryProgram ArithmeticHereditaryFacts
 ArithmeticIteratedEnvironmentSetup ArithmeticIteratedEnvironmentBounds ArithmeticIteratedEnvironmentModels
 ArithmeticIteratedEnvironmentModelSyntax ArithmeticIteratedEnvironmentSyntax ArithmeticOffsetEnvironmentSetup
 ArithmeticRawReplacementTotalModels ArithmeticRawReplacementTotalModelSyntax ArithmeticCountedModelSyntax
 ArithmeticOriginalModelExistence ArithmeticNormalizedModelExistence ArithmeticFiniteSetActions.
From PTSrk.SelfConsistency Require Import ArithmeticUniformRawWeakSyntax.
Module ArithmeticUniformRawWeakModels.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
 ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticPrefixRules.ArithmeticPrefixRules
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
 ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
 ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCallBounds.ArithmeticCallBounds
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticNormalizedProgram.ArithmeticNormalizedProgram.
Import ArithmeticHornProofs.ArithmeticHornProofs ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticClauseInvariant.ArithmeticClauseInvariant ArithmeticHornInstanceSyntax.ArithmeticHornInstanceSyntax ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticNormalizedConstruction.ArithmeticNormalizedConstruction ArithmeticReadbackShapeSyntax.ArithmeticReadbackShapeSyntax.

Import ArithmeticStrongInduction.ArithmeticStrongInduction.
Import ArithmeticReadbackRecoverySetup.ArithmeticReadbackRecoverySetup
 ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope.
Import ArithmeticReadbackRecoverySyntax.ArithmeticReadbackRecoverySyntax.
Import ArithmeticReadbackRecoveryBounds.ArithmeticReadbackRecoveryBounds.
Import ArithmeticUniformRawWeakSyntax.ArithmeticUniformRawWeakSyntax.
Definition with_total G f S N P F g h
 (HI:derives G (inputs f))
 (MS:derives G (model (common f) S (Succ (common f))))
 (MN:derives G (ArithmeticNormalizedFacts.model (common f) S (Succ (common f)) N (Succ (common f))))
 (MT:derives G (ArithmeticRawReplacementTotalSetup.conditions (whole f P F g h))) : derives G (output f).
Proof.
 pose proof (ArithmeticRawReplacementTotalSetup.source_model G _ MT) as MC.
 pose proof (ArithmeticRawReplacementTotalSetup.output_model G _ MT) as MO.
 pose proof (ArithmeticRawReplacementTotalSetup.raw_model G _ MT) as MD.
 pose proof (ArithmeticRawReplacementTotalSetup.environment_conditions G _ MT) as ME.
 pose proof (ArithmeticOffsetEnvironmentSetup.source_model G _ (ArithmeticIteratedEnvironmentSetup.offset_conditions G _ ME)) as MF.
 assert (BO:derives G (Le (f 0) (ArithmeticRawReplacementTotalSetup.bound (whole f P F g h)))).
 { eapply transitive;[apply base_original|exact (ArithmeticRawReplacementTotalSetup.source_cover G (whole f P F g h))]. }
 assert (BY:derives G (Le (f 6) (ArithmeticRawReplacementTotalSetup.bound (whole f P F g h)))).
 { eapply transitive;[apply base_raw|exact (ArithmeticRawReplacementTotalSetup.source_cover G (whole f P F g h))]. }
 pose proof (ArithmeticRelativeModelCarrier.two_model_fact G (f 2) (common f) (f 0) (common f) (f 1) S (f 3) N WeakTarget
 [f 15;f 17;f 18;f 19] (common_normal G f) (common_original G f) (source_original G f HI) MS (source_normal G f HI) MN (weak_source G f HI)) as HS.
 pose proof (ArithmeticHereditaryCarrier.two_model_fact G (f 4) (f 4) (f 0) (base f) (f 1) P (f 5) F ArithmeticHereditaryProgram.EnvScope
 [f 14;f 15;f 16] (reflexive G (f 4)) (base_original G f) (source_original G f HI) MC (source_environment G f HI) MF (environment_scope G f HI)) as HE.
 pose proof (ArithmeticRawReplacementCarrier.two_model_fact G (f 6) (ArithmeticRawReplacementTotalSetup.bound (whole f P F g h))
 (f 0) (ArithmeticRawReplacementTotalSetup.bound (whole f P F g h)) (f 1) (h 1) (f 7) (h 2) ArithmeticRawReplacementProgram.Replace
 [f 14;f 16;f 17;f 20] BY BO (source_original G f HI) MO (source_raw G f HI) MD (replace_source G f HI)) as HA.
 pose proof (ArithmeticRawReplacementCarrier.two_model_fact G (f 6) (ArithmeticRawReplacementTotalSetup.bound (whole f P F g h))
 (f 0) (ArithmeticRawReplacementTotalSetup.bound (whole f P F g h)) (f 1) (h 1) (f 7) (h 2) ArithmeticRawReplacementProgram.Replace
 [f 14;f 16;f 19;f 21] BY BO (source_original G f HI) MO (source_raw G f HI) MD (replace_reduct G f HI)) as HB.
 exact (ArithmeticRecoveredRawWeak.transport G (whole f P F g h) (common f) S N
 (f 8) (f 9) (f 10) (f 11) (f 12) (f 13) (f 14) (f 15) (f 16) (f 17) (f 18) (f 19) (f 20) (f 21)
 MT MS MN (base_common G f) (base_scope G f) (target_original G f HI) (target_normal G f HI)
 (target_original_capacity G f HI) (target_normal_capacity G f HI) HE HS HA HB
 (context_bound G f HI) (input_bound G f HI) (descriptor_bound G f HI) (output_bound G f HI)).
Defined.
Definition with_iterated G f S N P F g
 (HI:derives G (inputs f))
 (MS:derives G (model (common f) S (Succ (common f))))
 (MN:derives G (ArithmeticNormalizedFacts.model (common f) S (Succ (common f)) N (Succ (common f))))
 (ME:derives G (ArithmeticIteratedEnvironmentSetup.conditions (basis f P F g))) : derives G (output f).
Proof.
 pose proof (push 3 (ArithmeticRawReplacementTotalModelSyntax.cap (basis f P F g)) G _ HI) as PI;unfold raise in PI;rewrite inputs_rename in PI.
 pose proof (push 3 (ArithmeticRawReplacementTotalModelSyntax.cap (basis f P F g)) G _ MS) as PS;unfold raise in PS;rewrite model_rename in PS;cbn [rename_term] in PS;rewrite common_rename in PS.
 pose proof (push 3 (ArithmeticRawReplacementTotalModelSyntax.cap (basis f P F g)) G _ MN) as PN;unfold raise in PN;rewrite ArithmeticNormalizedFacts.model_rename in PN;cbn [rename_term] in PN;rewrite !common_rename in PN.
 pose proof (ArithmeticRawReplacementTotalModels.construct G (basis f P F g) ME) as EX.
 unfold ArithmeticRawReplacementTotalModelSyntax.package in EX.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact EX].
 unfold raise;rewrite output_rename.
 eapply (with_total _ (fun i=>up 3 (f i)) (up 3 S) (up 3 N) (up 3 P) (up 3 F) (fun i=>up 3 (g i)) (fun i=>Var (2-i)));
 [relax PI|relax PS|relax PN|].
 unfold whole,up;rewrite <- (basis_rename f P F g (fun i=>3+i));apply here.
Defined.
Definition with_base G f S N P F
 (HI:derives G (inputs f))
 (MS:derives G (model (common f) S (Succ (common f))))
 (MN:derives G (ArithmeticNormalizedFacts.model (common f) S (Succ (common f)) N (Succ (common f))))
 (MP:derives G (model (base f) P (Succ (base f))))
 (MF:derives G (ArithmeticHereditaryFacts.model (f 4) P (Succ (base f)) F (Succ (f 4)))) : derives G (output f).
Proof.
 pose (C:=ArithmeticFiniteSetActions.capacity (Succ (ArithmeticIteratedEnvironmentBounds.target_limit (base f) (f 4)))).
 pose proof (push 8 C G _ HI) as PI;unfold raise in PI;rewrite inputs_rename in PI.
 pose proof (push 8 C G _ MS) as PS;unfold raise in PS;rewrite model_rename in PS;cbn [rename_term] in PS;rewrite common_rename in PS.
 pose proof (push 8 C G _ MN) as PN;unfold raise in PN;rewrite ArithmeticNormalizedFacts.model_rename in PN;cbn [rename_term] in PN;rewrite !common_rename in PN.
 pose proof (ArithmeticIteratedEnvironmentModels.construct G (base f) (f 4) P F MP MF) as EX.
 unfold ArithmeticIteratedEnvironmentModelSyntax.package in EX.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact EX].
 unfold raise;rewrite output_rename.
 eapply (with_iterated _ (fun i=>up 8 (f i)) (up 8 S) (up 8 N) (up 8 P) (up 8 F) (fun i=>Var (7-i)));
 [relax PI|relax PS|relax PN|].
 unfold basis,up;rewrite <- (base_rename f (fun i=>8+i));apply here.
Defined.
End ArithmeticUniformRawWeakModels.
Print Assumptions ArithmeticUniformRawWeakModels.with_total.
Print Assumptions ArithmeticUniformRawWeakModels.with_base.
