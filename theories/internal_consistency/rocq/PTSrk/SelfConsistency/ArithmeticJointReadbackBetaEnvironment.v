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
Module ArithmeticJointReadbackBetaEnvironment.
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
Definition push_data P l a n I u U:=And (scoped P n (Succ n) (binary GExtend I u))
 (And (scoped P n (Succ n) (binary GExtend I U))
 (And (environment P n (Succ n) (binary GExtend I u) (binary GExtend I U) l)
 (And (listed P a (binary GExtend I u)) (listed P a (binary GExtend I U))))).
Lemma push_data_rename P l a n I u U rho : rename_formula rho (push_data P l a n I u U)=
 push_data (rename_parameters rho P) (rename_term rho l) (rename_term rho a) (rename_term rho n)
 (rename_term rho I) (rename_term rho u) (rename_term rho U).
Proof. unfold push_data;cbn [rename_formula];rewrite !scoped_rename,environment_rename,!listed_rename,!binary_rename;reflexivity. Qed.
Definition normal_scope G P n u d U q (HM:derives G (conditions P))
 (HU:derives G (read P ArithmeticNormalizedProgram.ReadN n u d U q))
 (BN:derives G (Le n (context_limit P))) (BU:derives G (Le U (Exp (code_log P)))) :
 derives G (scope P n U).
Proof.
 eapply (ArithmeticReadbackScopes.endpoint_scope G ArithmeticReadbackScopeSyntax.NormalRead true
 (normal_bound P) (syntax_bound P) (syntax_bound P) (syntax_table P) (normal_table P) (syntax_table P) n u d U);
 [apply reflexive|exact (original_model G P HM)|exact (original_model G P HM)|exact (normal_model G P HM)|exact (and_right _ _ _ HU)|].
 exact (scope_head G P n U HM BN BU).
Defined.
Definition small_count G P l w s a e n k j U (HM:derives G (conditions P))
 (HC:derives G (common P l w s a e n k)) (HU:derives G (scope P j U))
 (BU:derives G (Le U (source_bound P))) : derives G (counted P a U).
Proof.
 eapply ArithmeticScopedNodeWitness.bounded;
 [exact (original_model G P HM)|exact (node_model G P HM)|exact (count_capacity G P HM)|exact HU|].
 eapply transitive;[exact BU|apply forget_successor;exact (common_source_count G P l w s a e n k HC)].
Defined.
Definition append_data G P l a n I u (HM:derives G (conditions P))
 (HR:derives G (ArithmeticJointReadbackIdentitySyntax.ready P l a))
 (HI:derives G (bundle P l a n I)) (HU:derives G (scope P n u))
 (CU:derives G (counted P a u)) (BN:derives G (Le (Succ n) (context_limit P)))
 (BE:derives G (Le (binary GExtend I u) (Exp (code_log P)))) : derives G
 (And (scoped P n (Succ n) (binary GExtend I u)) (listed P a (binary GExtend I u))).
Proof.
 apply and_intro.
 - eapply ArithmeticHereditaryConstructors.scope_extension;
   [exact (environment_model G P HM)|exact (and_left _ _ _ HI)|exact HU|].
   eapply ArithmeticJointReadbackIdentityValues.scope_query;[exact HM|apply forget_successor;exact BN|exact BN|exact BE].
 - pose proof (narrow G P (Exp a) HM (ArithmeticDigitBounds.positive G a)
   (ArithmeticExponentLaws.monotone G a (count_log P) (ArithmeticJointReadbackIdentityValues.ready_count G P l a HR))) as WM.
   eapply ArithmeticEnvironmentNodes.extend_entry;
   [exact (ArithmeticEnvironmentNodesSetup.list_model G _ WM)|exact (and_right _ _ _ (and_right _ _ _ HI))|exact CU|].
   exact (ArithmeticEnvironmentNodesSetup.list_head G (worker_frame P (Exp a)) (binary GExtend I u) WM (code_map G P _ HM BE)).
Defined.
Definition prepare G P l w s a e n k I u d U q (HM:derives G (conditions P))
 (HC:derives G (common P l w s a e n k)) (HS:derives G (Le (Succ Zero) s))
 (HI:derives G (identity P n I)) (HU:derives G (read P ArithmeticNormalizedProgram.ReadN n u d U q))
 (HQ:derives G (Le q (Exp l))) (SU:derives G (scope P n u)) (CU:derives G (counted P a u))
 (BU:derives G (Le U (source_bound P))) (BN:derives G (Le (Succ n) (context_limit P)))
 (BE:derives G (Le (binary GExtend I u) (Exp (code_log P))))
 (BF:derives G (Le (binary GExtend I U) (Exp (code_log P)))) :
 derives G (push_data P l a n I u U).
Proof.
 pose proof (ArithmeticJointReadbackIdentity.ready_common G P l w s a e n k HC HS) as HR.
 pose proof (ArithmeticJointReadbackIdentity.from_identity G P l a n I HM HR HI) as ID.
 assert (SN:derives G (scope P n U)).
 { eapply normal_scope;[exact HM|exact HU|apply forget_successor;exact BN|].
   eapply transitive;[exact BU|exact (ArithmeticJointReadbackIdentityValues.ready_code G P l a HR)]. }
 pose proof (append_data G P l a n I u HM HR ID SU CU BN BE) as EX.
 pose proof (append_data G P l a n I U HM HR ID SN
 (small_count G P l w s a e n k n U HM HC SN BU) BN BF) as FX.
 apply and_intro;[exact (and_left _ _ _ EX)|apply and_intro;[exact (and_left _ _ _ FX)|]].
 apply and_intro.
 - eapply ArithmeticReadbackSupportEnvironment.extension;
   [exact (environment_model G P HM)|exact (and_left _ _ _ (and_right _ _ _ ID))|].
   eapply ArithmeticReadbackSupportSyntax.from_supported;
   [exact (mass_model G P HM)|exact (input_mass G P l w s a e n k HC)|exact HQ|exact HU].
 - apply and_intro;[exact (and_right _ _ _ EX)|exact (and_right _ _ _ FX)].
Defined.
End ArithmeticJointReadbackBetaEnvironment.
Print Assumptions ArithmeticJointReadbackBetaEnvironment.prepare.
