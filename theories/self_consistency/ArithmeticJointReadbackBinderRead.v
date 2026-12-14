(** Literal annotated-binder readback inversion. Both child readbacks
    follow from the parent fact in the same normalized least graph. *)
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
From PTSrk.SelfConsistency Require Import ArithmeticWorkerWorkInversion.
Module ArithmeticJointReadbackBinderRead.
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
Definition read_value P k t u c d N U:=And
 (ArithmeticNormalizedFacts.fact (normal_table P) (Succ (normal_bound P)) ArithmeticNormalizedProgram.ReadN [k;t;c;N])
 (ArithmeticNormalizedFacts.fact (normal_table P) (Succ (normal_bound P)) ArithmeticNormalizedProgram.ReadN [Succ k;u;d;U]).
Lemma read_value_rename P k t u c d N U rho : rename_formula rho (read_value P k t u c d N U)=
 read_value (rename_parameters rho P) (rename_term rho k) (rename_term rho t) (rename_term rho u)
 (rename_term rho c) (rename_term rho d) (rename_term rho N) (rename_term rho U).
Proof. unfold read_value;cbn [rename_formula];rewrite !ArithmeticNormalizedFacts.fact_rename;reflexivity. Qed.
Definition read_branch G P lam k t u c d N U :
 branch (ArithmeticReadbackNodeCases.clause (node lam)) G (normal_bound P) (syntax_table P) (Succ (syntax_bound P))
 (normal_table P) (Succ (normal_bound P))
 (ArithmeticNormalizedProgram.query (ArithmeticReadbackFunctionSyntax.op lam)
 [k;binary (tag (node lam)) t u;binary (ArithmeticReadbackNodeCases.certificate_tag (node lam)) c d;binary (tag (node lam)) N U])
 (read_value P k t u c d N U).
Proof.
 unfold branch;rewrite ArithmeticReadbackNodeCases.local_size;unfold ArithmeticQuantifierBlocks.raise;rewrite read_value_rename.
 match goal with |-derives ?K _=>pose proof (argument K (ArithmeticReadbackNodeCases.clause (node lam)) (syntax_table P) (Succ (syntax_bound P)) (normal_table P) (Succ (normal_bound P))
 (ArithmeticNormalizedProgram.slot (ArithmeticReadbackFunctionSyntax.op lam)) (ArithmeticReadbackNodeCases.arguments (node lam)) [k;binary (tag (node lam)) t u;binary (ArithmeticReadbackNodeCases.certificate_tag (node lam)) c d;binary (tag (node lam)) N U] 0 ltac:(destruct lam;reflexivity) (here _ _)) as EN end.
 match goal with |-derives ?K _=>pose proof (argument K (ArithmeticReadbackNodeCases.clause (node lam)) (syntax_table P) (Succ (syntax_bound P)) (normal_table P) (Succ (normal_bound P))
 (ArithmeticNormalizedProgram.slot (ArithmeticReadbackFunctionSyntax.op lam)) (ArithmeticReadbackNodeCases.arguments (node lam)) [k;binary (tag (node lam)) t u;binary (ArithmeticReadbackNodeCases.certificate_tag (node lam)) c d;binary (tag (node lam)) N U] 1 ltac:(destruct lam;reflexivity) (here _ _)) as ET end.
 match goal with |-derives ?K _=>pose proof (argument K (ArithmeticReadbackNodeCases.clause (node lam)) (syntax_table P) (Succ (syntax_bound P)) (normal_table P) (Succ (normal_bound P))
 (ArithmeticNormalizedProgram.slot (ArithmeticReadbackFunctionSyntax.op lam)) (ArithmeticReadbackNodeCases.arguments (node lam)) [k;binary (tag (node lam)) t u;binary (ArithmeticReadbackNodeCases.certificate_tag (node lam)) c d;binary (tag (node lam)) N U] 2 ltac:(destruct lam;reflexivity) (here _ _)) as EC end.
 match goal with |-derives ?K _=>pose proof (argument K (ArithmeticReadbackNodeCases.clause (node lam)) (syntax_table P) (Succ (syntax_bound P)) (normal_table P) (Succ (normal_bound P))
 (ArithmeticNormalizedProgram.slot (ArithmeticReadbackFunctionSyntax.op lam)) (ArithmeticReadbackNodeCases.arguments (node lam)) [k;binary (tag (node lam)) t u;binary (ArithmeticReadbackNodeCases.certificate_tag (node lam)) c d;binary (tag (node lam)) N U] 3 ltac:(destruct lam;reflexivity) (here _ _)) as EV end.
 match goal with |-derives ?K _=>
 pose proof (ArithmeticReadbackNodeCases.first_premise K (node lam) (syntax_table P) (Succ (syntax_bound P)) (normal_table P) (Succ (normal_bound P)) (ArithmeticNormalizedProgram.query (ArithmeticReadbackFunctionSyntax.op lam) [k;binary (tag (node lam)) t u;binary (ArithmeticReadbackNodeCases.certificate_tag (node lam)) c d;binary (tag (node lam)) N U]) (here _ _)) as RT;
 pose proof (ArithmeticReadbackNodeCases.second_premise K (node lam) (syntax_table P) (Succ (syntax_bound P)) (normal_table P) (Succ (normal_bound P)) (ArithmeticNormalizedProgram.query (ArithmeticReadbackFunctionSyntax.op lam) [k;binary (tag (node lam)) t u;binary (ArithmeticReadbackNodeCases.certificate_tag (node lam)) c d;binary (tag (node lam)) N U]) (here _ _)) as RU end.
 cbn [ArithmeticReadbackNodeCases.arguments nth] in EN,ET,EC,EV;
 rewrite ArithmeticReadbackNodeCases.local_size in EN,ET,EC,EV.
 unfold up in ET,EC,EV;rewrite binary_rename in ET,EC,EV.
 replace (ArithmeticReadbackNodeCases.first_normal (node lam)) with true in RT by (destruct lam;reflexivity).
 rewrite next_binder in RU.
 apply and_intro.
 - eapply ArithmeticFactTransport.transport;[|exact RT].
   split;[exact EN|split;[eapply binary_first;exact ET|split;[eapply binary_first;exact EC|split;[eapply binary_first;exact EV|exact tt]]]].
 - eapply ArithmeticFactTransport.transport;[|exact RU].
   split;[apply successor;exact EN|split;[eapply binary_second;exact ET|split;[eapply binary_second;exact EC|split;[eapply binary_second;exact EV|exact tt]]]].
Defined.
Definition binder_read G P lam k t u c d N U (HM:derives G (conditions P))
 (HF:derives G (ArithmeticNormalizedFacts.fact (normal_table P) (Succ (normal_bound P))
 (ArithmeticReadbackFunctionSyntax.op lam)
 [k;binary (tag (node lam)) t u;binary (ArithmeticReadbackNodeCases.certificate_tag (node lam)) c d;binary (tag (node lam)) N U])) :
 derives G (read_value P k t u c d N U).
Proof.
 destruct lam.
 - pose proof (ArithmeticNormalizedInversion.selected_view G ArithmeticNormalizedProgram.ReadN 2 CAbstraction _
   (ArithmeticNormalizedInversion.normal_script_plan CAbstraction) _ _ _ _ _
   [k;binary TLam t u;binary CAbstraction c d;binary TLam N U] (ArithmeticTreeCodes.pair_term c d) eq_refl (normal_model G P HM) HF) as HV.
   eapply ArithmeticRelativeHornCases.run;[|exact HV];split;[apply (read_branch _ _ true)|exact tt].
 - pose proof (ArithmeticNormalizedInversion.atomic_invert G TPi (normal_bound P) (syntax_table P) (Succ (syntax_bound P)) (normal_table P) (Succ (normal_bound P)) k (ArithmeticTreeCodes.pair_term t u) (binary TPi c d) (binary TPi N U) (normal_model G P HM) HF) as HV.
   eapply ArithmeticRelativeHornCases.run;[|exact HV];split;[apply (read_branch _ _ false)|exact tt].
Defined.
End ArithmeticJointReadbackBinderRead.
Print Assumptions ArithmeticJointReadbackBinderRead.binder_read.
