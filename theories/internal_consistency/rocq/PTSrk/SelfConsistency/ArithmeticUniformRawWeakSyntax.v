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
Module ArithmeticUniformRawWeakSyntax.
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
(** The vector contains B,R,V,T,H,K,Y,J,W,U,Z,Q,L,D,n,k,E,t,d,s,x,y.
    Only actual source facts, supplied target models and numerical bounds occur. *)
Definition inputs (f:nat->term):=ArithmeticCountedModelSyntax.conjunction [
 model (f 0) (f 1) (Succ (f 0));
 ArithmeticNormalizedFacts.model (f 2) (f 1) (Succ (f 0)) (f 3) (Succ (f 2));
 ArithmeticHereditaryFacts.model (f 4) (f 1) (Succ (f 0)) (f 5) (Succ (f 4));
 ArithmeticRawReplacementProgram.model (f 6) (f 1) (Succ (f 0)) (f 7) (Succ (f 6));
 model (f 8) (f 9) (Succ (f 8));
 ArithmeticNormalizedFacts.model (f 10) (f 9) (Succ (f 8)) (f 11) (Succ (f 10));
 Le (ArithmeticRecoveredRawWeak.original_capacity (f 12)) (f 8);
 Le (ArithmeticRecoveredRawWeak.normal_capacity (f 12) (f 13)) (f 10);
 ArithmeticHereditaryFacts.fact (f 5) (Succ (f 4)) ArithmeticHereditaryProgram.EnvScope [f 14;f 15;f 16];
 ArithmeticNormalizedFacts.fact (f 3) (Succ (f 2)) WeakTarget [f 15;f 17;f 18;f 19];
 ArithmeticRawReplacementProgram.fact (f 7) (Succ (f 6)) ArithmeticRawReplacementProgram.Replace [f 14;f 16;f 17;f 20];
 ArithmeticRawReplacementProgram.fact (f 7) (Succ (f 6)) ArithmeticRawReplacementProgram.Replace [f 14;f 16;f 19;f 21];
 Le (f 14) (f 12);
 Le (f 20) (f 12);
 Le (f 18) (f 13);
 Le (f 21) (f 12)].
Definition output (f:nat->term):=ArithmeticNormalizedFacts.fact (f 11) (Succ (f 10)) WeakTarget [f 14;f 20;f 18;f 21].
Lemma inputs_rename f r : rename_formula r (inputs f)=inputs (fun i=>rename_term r (f i)).
Proof. unfold inputs;cbn [ArithmeticCountedModelSyntax.conjunction rename_formula];
 rewrite !model_rename,!ArithmeticNormalizedFacts.model_rename,ArithmeticHereditaryFacts.model_rename,
 ArithmeticRawReplacementProgram.model_rename,ArithmeticRecoveredRawWeak.original_capacity_rename,
 ArithmeticRecoveredRawWeak.normal_capacity_rename,ArithmeticHereditaryFacts.fact_rename,
 ArithmeticNormalizedFacts.fact_rename,!ArithmeticRawReplacementProgram.fact_rename;reflexivity. Qed.
Lemma output_rename f r : rename_formula r (output f)=output (fun i=>rename_term r (f i)).
Proof. unfold output;rewrite ArithmeticNormalizedFacts.fact_rename;reflexivity. Qed.
Definition source_original G f (HI:derives G (inputs f)) : derives G (model (f 0) (f 1) (Succ (f 0))).
Proof. do 0 apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition source_normal G f (HI:derives G (inputs f)) : derives G (ArithmeticNormalizedFacts.model (f 2) (f 1) (Succ (f 0)) (f 3) (Succ (f 2))).
Proof. do 1 apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition source_environment G f (HI:derives G (inputs f)) : derives G (ArithmeticHereditaryFacts.model (f 4) (f 1) (Succ (f 0)) (f 5) (Succ (f 4))).
Proof. do 2 apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition source_raw G f (HI:derives G (inputs f)) : derives G (ArithmeticRawReplacementProgram.model (f 6) (f 1) (Succ (f 0)) (f 7) (Succ (f 6))).
Proof. do 3 apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition target_original G f (HI:derives G (inputs f)) : derives G (model (f 8) (f 9) (Succ (f 8))).
Proof. do 4 apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition target_normal G f (HI:derives G (inputs f)) : derives G (ArithmeticNormalizedFacts.model (f 10) (f 9) (Succ (f 8)) (f 11) (Succ (f 10))).
Proof. do 5 apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition target_original_capacity G f (HI:derives G (inputs f)) : derives G (Le (ArithmeticRecoveredRawWeak.original_capacity (f 12)) (f 8)).
Proof. do 6 apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition target_normal_capacity G f (HI:derives G (inputs f)) : derives G (Le (ArithmeticRecoveredRawWeak.normal_capacity (f 12) (f 13)) (f 10)).
Proof. do 7 apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition environment_scope G f (HI:derives G (inputs f)) : derives G (ArithmeticHereditaryFacts.fact (f 5) (Succ (f 4)) ArithmeticHereditaryProgram.EnvScope [f 14;f 15;f 16]).
Proof. do 8 apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition weak_source G f (HI:derives G (inputs f)) : derives G (ArithmeticNormalizedFacts.fact (f 3) (Succ (f 2)) WeakTarget [f 15;f 17;f 18;f 19]).
Proof. do 9 apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition replace_source G f (HI:derives G (inputs f)) : derives G (ArithmeticRawReplacementProgram.fact (f 7) (Succ (f 6)) ArithmeticRawReplacementProgram.Replace [f 14;f 16;f 17;f 20]).
Proof. do 10 apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition replace_reduct G f (HI:derives G (inputs f)) : derives G (ArithmeticRawReplacementProgram.fact (f 7) (Succ (f 6)) ArithmeticRawReplacementProgram.Replace [f 14;f 16;f 19;f 21]).
Proof. do 11 apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition context_bound G f (HI:derives G (inputs f)) : derives G (Le (f 14) (f 12)).
Proof. do 12 apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition input_bound G f (HI:derives G (inputs f)) : derives G (Le (f 20) (f 12)).
Proof. do 13 apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition descriptor_bound G f (HI:derives G (inputs f)) : derives G (Le (f 18) (f 13)).
Proof. do 14 apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition output_bound G f (HI:derives G (inputs f)) : derives G (Le (f 21) (f 12)).
Proof. do 15 apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition common (f:nat->term):=Add (f 0) (f 2).
Definition base (f:nat->term):=Add (common f) (Add (f 6) (invoke Scope [common f;common f])).
Lemma common_rename f r : rename_term r (common f)=common (fun i=>rename_term r (f i)).
Proof. reflexivity. Qed.
Lemma base_rename f r : rename_term r (base f)=base (fun i=>rename_term r (f i)).
Proof. unfold base;cbn [rename_term];rewrite invoke_rename;reflexivity. Qed.
Definition common_original G f : derives G (Le (f 0) (common f)).
Proof. apply ArithmeticAdditionCancellation.extend_right. Defined.
Definition common_normal G f : derives G (Le (f 2) (common f)).
Proof. apply ArithmeticDigitBounds.extend_left. Defined.
Definition base_common G f : derives G (Le (common f) (base f)).
Proof. apply ArithmeticAdditionCancellation.extend_right. Defined.
Definition base_original G f : derives G (Le (f 0) (base f)).
Proof. eapply transitive;[apply common_original|apply base_common]. Defined.
Definition base_raw G f : derives G (Le (f 6) (base f)).
Proof. eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticDigitBounds.extend_left]. Defined.
Definition base_scope G f : derives G (Le (invoke Scope [common f;common f]) (base f)).
Proof. eapply transitive;apply ArithmeticDigitBounds.extend_left. Defined.
Definition basis f P F (g:nat->term):=ArithmeticIteratedEnvironmentBounds.instance (base f) (f 4) P F
 (g 0) (g 1) (g 2) (g 3) (g 4) (g 5) (g 6) (g 7).
Lemma basis_rename f P F g r : ArithmeticIteratedEnvironmentSetup.rename_parameters r (basis f P F g)=
 basis (fun i=>rename_term r (f i)) (rename_term r P) (rename_term r F) (fun i=>rename_term r (g i)).
Proof. unfold basis;rewrite ArithmeticIteratedEnvironmentBounds.instance_rename,base_rename;reflexivity. Qed.
Definition whole f P F g (h:nat->term):=ArithmeticRawReplacementTotalSetup.RawReplacementTotalParameters (basis f P F g) (h 0) (h 1) (h 2).
Lemma whole_rename f P F g h r : ArithmeticRawReplacementTotalSetup.rename_parameters r (whole f P F g h)=
 whole (fun i=>rename_term r (f i)) (rename_term r P) (rename_term r F) (fun i=>rename_term r (g i)) (fun i=>rename_term r (h i)).
Proof. unfold whole.
 change (ArithmeticRawReplacementTotalSetup.RawReplacementTotalParameters
 (ArithmeticIteratedEnvironmentSetup.rename_parameters r (basis f P F g))
 (rename_term r (h 0)) (rename_term r (h 1)) (rename_term r (h 2)) =
 ArithmeticRawReplacementTotalSetup.RawReplacementTotalParameters
 (basis (fun i=>rename_term r (f i)) (rename_term r P) (rename_term r F) (fun i=>rename_term r (g i)))
 (rename_term r (h 0)) (rename_term r (h 1)) (rename_term r (h 2))).
 rewrite basis_rename;reflexivity. Qed.
End ArithmeticUniformRawWeakSyntax.
Print Assumptions ArithmeticUniformRawWeakSyntax.base_scope.
