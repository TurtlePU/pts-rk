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
From PTSrk.SelfConsistency Require Import ArithmeticUniformRawWeakModels.
Module ArithmeticUniformRawWeak.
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
Import ArithmeticUniformRawWeakModels.ArithmeticUniformRawWeakModels.
Definition after_base G f S N P
 (HI:derives G (inputs f))
 (MS:derives G (model (common f) S (Succ (common f))))
 (MN:derives G (ArithmeticNormalizedFacts.model (common f) S (Succ (common f)) N (Succ (common f))))
 (MP:derives G (model (base f) P (Succ (base f)))) : derives G (output f).
Proof.
 pose proof (renaming _ _ Datatypes.S HI) as PI;rewrite inputs_rename in PI.
 pose proof (renaming _ _ Datatypes.S MS) as PS;rewrite model_rename in PS;cbn [rename_term] in PS;rewrite ?common_rename in PS.
 pose proof (renaming _ _ Datatypes.S MN) as PN;rewrite ArithmeticNormalizedFacts.model_rename in PN;cbn [rename_term] in PN;rewrite ?common_rename in PN.
 pose proof (renaming _ _ Datatypes.S MP) as PP;rewrite model_rename in PP;cbn [rename_term] in PP;rewrite ?base_rename in PP.
 eapply ex_elim;[exact (ArithmeticHereditaryFacts.exists_model G (f 4) P (Succ (base f)) (Succ (f 4)))|].
 unfold shift_formula;rewrite output_rename.
 eapply (with_base _ (fun i=>shift_term (f i)) (shift_term S) (shift_term N) (shift_term P) (Var 0));
 [apply under;exact PI|apply under;exact PS|apply under;exact PN|apply under;exact PP|eapply and_right;apply here].
Defined.
Definition after_normal G f S N
 (HI:derives G (inputs f))
 (MS:derives G (model (common f) S (Succ (common f))))
 (MN:derives G (ArithmeticNormalizedFacts.model (common f) S (Succ (common f)) N (Succ (common f)))) : derives G (output f).
Proof.
 pose proof (renaming _ _ Datatypes.S HI) as PI;rewrite inputs_rename in PI.
 pose proof (renaming _ _ Datatypes.S MS) as PS;rewrite model_rename in PS;cbn [rename_term] in PS;rewrite ?common_rename in PS.
 pose proof (renaming _ _ Datatypes.S MN) as PN;rewrite ArithmeticNormalizedFacts.model_rename in PN;cbn [rename_term] in PN;rewrite ?common_rename in PN.
 eapply ex_elim;[exact (ArithmeticOriginalModelExistence.exists_model G (base f) (Succ (base f)))|].
 unfold shift_formula;rewrite output_rename.
 eapply (after_base _ (fun i=>shift_term (f i)) (shift_term S) (shift_term N) (Var 0));
 [apply under;exact PI|apply under;exact PS|apply under;exact PN|eapply and_right;apply here].
Defined.
Definition after_source G f S
 (HI:derives G (inputs f))
 (MS:derives G (model (common f) S (Succ (common f)))) : derives G (output f).
Proof.
 pose proof (renaming _ _ Datatypes.S HI) as PI;rewrite inputs_rename in PI.
 pose proof (renaming _ _ Datatypes.S MS) as PS;rewrite model_rename in PS;cbn [rename_term] in PS;rewrite ?common_rename in PS.
 eapply ex_elim;[exact (ArithmeticNormalizedModelExistence.exists_model G (common f) S (Succ (common f)) (Succ (common f)))|].
 unfold shift_formula;rewrite output_rename.
 eapply (after_normal _ (fun i=>shift_term (f i)) (shift_term S) (Var 0));
 [apply under;exact PI|apply under;exact PS|eapply and_right;apply here].
Defined.
Definition transport G f (HI:derives G (inputs f)) : derives G (output f).
Proof.
 pose proof (renaming _ _ Datatypes.S HI) as PI;rewrite inputs_rename in PI.
 eapply ex_elim;[exact (ArithmeticOriginalModelExistence.exists_model G (common f) (Succ (common f)))|].
 unfold shift_formula;rewrite output_rename.
 eapply (after_source _ (fun i=>shift_term (f i)) (Var 0));[apply under;exact PI|eapply and_right;apply here].
Defined.
Definition sentence:=ArithmeticQuantifierBlocks.alls 22
 (Imp (inputs (fun i=>Var (21-i))) (output (fun i=>Var (21-i)))).
Definition universal : derives [] sentence.
Proof. unfold sentence;do 22 apply all_intro;apply imp_intro,transport,here. Defined.
End ArithmeticUniformRawWeak.
Print Assumptions ArithmeticUniformRawWeak.transport.
Print Assumptions ArithmeticUniformRawWeak.universal.
