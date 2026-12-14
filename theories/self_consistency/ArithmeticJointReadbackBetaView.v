(** Exact beta and cutoff-zero substitution work views. *)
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
Module ArithmeticJointReadbackBetaView.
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
Definition apply_value P r n (A:term) B U v w r0 ws:=And (Eq (Succ r0) r) (And (Eq (Succ ws) w) (worked P ArithmeticWorkerWorkProgram.Substitute [r0;Zero;n;B;U;v] ws)).
Definition apply_view P r n A B U v w:=exists_block 2 (work_bound P)
 (apply_value (up_parameters 2 P) (up 2 r) (up 2 n) (up 2 A) (up 2 B) (up 2 U) (up 2 v) (up 2 w) (Var 1) (Var 0)).
Lemma apply_value_rename P r n A B U v w r0 ws rho : rename_formula rho (apply_value P r n A B U v w r0 ws)=
 apply_value (rename_parameters rho P) (rename_term rho r) (rename_term rho n) (rename_term rho A) (rename_term rho B) (rename_term rho U) (rename_term rho v) (rename_term rho w) (rename_term rho r0) (rename_term rho ws).
Proof. unfold apply_value;cbn [rename_formula];rewrite !worked_rename.
 reflexivity. Qed.
Lemma apply_value_subst P r n A B U v w r0 ws rho : subst_formula rho (apply_value P r n A B U v w r0 ws)=
 apply_value (subst_parameters rho P) (subst_term rho r) (subst_term rho n) (subst_term rho A) (subst_term rho B) (subst_term rho U) (subst_term rho v) (subst_term rho w) (subst_term rho r0) (subst_term rho ws).
Proof. unfold apply_value;cbn [subst_formula];rewrite !worked_subst.
 reflexivity. Qed.
Lemma apply_view_rename P r n A B U v w rho : rename_formula rho (apply_view P r n A B U v w)=
 apply_view (rename_parameters rho P) (rename_term rho r) (rename_term rho n) (rename_term rho A) (rename_term rho B) (rename_term rho U) (rename_term rho v) (rename_term rho w).
Proof. unfold apply_view;rewrite block_rename,apply_value_rename,up_parameters_rename,!up_rename;cbn [rename_term];reflexivity. Qed.
Definition apply_introduce G P r n A B U v w r0 ws
 (ER:derives G (Eq (Succ r0) r)) (EW:derives G (Eq (Succ ws) w))
 (HF:derives G (worked P ArithmeticWorkerWorkProgram.Substitute [r0;Zero;n;B;U;v] ws)) : derives G (apply_view P r n A B U v w).
Proof.
 unfold apply_view;eapply (ArithmeticWitnessAssignments.witnesses _ 2 _ _ (fun i=>match i with 0=>ws|_=>r0 end)).
 - intros [|[|i]] HI;try lia;apply reflects.
   + exact (field_bound G (work_table P) (Succ (work_bound P)) (ArithmeticWorkerWorkProgram.slot ArithmeticWorkerWorkProgram.Substitute) [r0;Zero;n;B;U;v;ws] 6 HF).
   + exact (field_bound G (work_table P) (Succ (work_bound P)) (ArithmeticWorkerWorkProgram.slot ArithmeticWorkerWorkProgram.Substitute) [r0;Zero;n;B;U;v;ws] 0 HF).
 - rewrite apply_value_subst,parameters_assign,!assign_up;cbn [subst_term].
   apply and_intro;[assumption|apply and_intro;assumption].
Defined.
Definition apply_branch G P r n A B U v w :
 branch ArithmeticWorkerWorkProgram.apply_beta G (work_bound P) (source_table P) (Succ (source_bound P)) (work_table P) (Succ (work_bound P))
 (ArithmeticWorkerWorkProgram.query ArithmeticWorkerWorkProgram.Apply [r;n;binary TLam A B;U;v] w) (apply_view P r n A B U v w).
Proof.
 unfold branch;change (derives
 (matrix ArithmeticWorkerWorkProgram.apply_beta (source_table P) (Succ (source_bound P)) (work_table P) (Succ (work_bound P))
 (ArithmeticWorkerWorkProgram.query ArithmeticWorkerWorkProgram.Apply [r;n;binary TLam A B;U;v] w)::context 7 (work_bound P) G)
 (ArithmeticQuantifierBlocks.raise 7 (apply_view P r n A B U v w))).
 unfold ArithmeticQuantifierBlocks.raise;rewrite apply_view_rename.
 match goal with |-derives ?K _=>pose proof (argument K ArithmeticWorkerWorkProgram.apply_beta (source_table P) (Succ (source_bound P)) (work_table P) (Succ (work_bound P))
 (ArithmeticWorkerWorkProgram.slot ArithmeticWorkerWorkProgram.Apply) [Succ (Var 0);Var 1;binary TLam (Var 2) (Var 3);Var 4;Var 5;Succ (Var 6)] [r;n;binary TLam A B;U;v;w] 0 eq_refl (here _ _)) as ER end.
 match goal with |-derives ?K _=>pose proof (argument K ArithmeticWorkerWorkProgram.apply_beta (source_table P) (Succ (source_bound P)) (work_table P) (Succ (work_bound P))
 (ArithmeticWorkerWorkProgram.slot ArithmeticWorkerWorkProgram.Apply) [Succ (Var 0);Var 1;binary TLam (Var 2) (Var 3);Var 4;Var 5;Succ (Var 6)] [r;n;binary TLam A B;U;v;w] 1 eq_refl (here _ _)) as EN end.
 match goal with |-derives ?K _=>pose proof (argument K ArithmeticWorkerWorkProgram.apply_beta (source_table P) (Succ (source_bound P)) (work_table P) (Succ (work_bound P))
 (ArithmeticWorkerWorkProgram.slot ArithmeticWorkerWorkProgram.Apply) [Succ (Var 0);Var 1;binary TLam (Var 2) (Var 3);Var 4;Var 5;Succ (Var 6)] [r;n;binary TLam A B;U;v;w] 2 eq_refl (here _ _)) as ET end.
 match goal with |-derives ?K _=>pose proof (argument K ArithmeticWorkerWorkProgram.apply_beta (source_table P) (Succ (source_bound P)) (work_table P) (Succ (work_bound P))
 (ArithmeticWorkerWorkProgram.slot ArithmeticWorkerWorkProgram.Apply) [Succ (Var 0);Var 1;binary TLam (Var 2) (Var 3);Var 4;Var 5;Succ (Var 6)] [r;n;binary TLam A B;U;v;w] 3 eq_refl (here _ _)) as EU end.
 match goal with |-derives ?K _=>pose proof (argument K ArithmeticWorkerWorkProgram.apply_beta (source_table P) (Succ (source_bound P)) (work_table P) (Succ (work_bound P))
 (ArithmeticWorkerWorkProgram.slot ArithmeticWorkerWorkProgram.Apply) [Succ (Var 0);Var 1;binary TLam (Var 2) (Var 3);Var 4;Var 5;Succ (Var 6)] [r;n;binary TLam A B;U;v;w] 4 eq_refl (here _ _)) as EV end.
 match goal with |-derives ?K _=>pose proof (argument K ArithmeticWorkerWorkProgram.apply_beta (source_table P) (Succ (source_bound P)) (work_table P) (Succ (work_bound P))
 (ArithmeticWorkerWorkProgram.slot ArithmeticWorkerWorkProgram.Apply) [Succ (Var 0);Var 1;binary TLam (Var 2) (Var 3);Var 4;Var 5;Succ (Var 6)] [r;n;binary TLam A B;U;v;w] 5 eq_refl (here _ _)) as EW end.
 match goal with |-derives ?K _=>pose proof (recursive_premise K ArithmeticWorkerWorkProgram.apply_beta (source_table P) (Succ (source_bound P)) (work_table P) (Succ (work_bound P))
 (ArithmeticWorkerWorkProgram.query ArithmeticWorkerWorkProgram.Apply [r;n;binary TLam A B;U;v] w) 0 (ArithmeticWorkerWorkProgram.slot ArithmeticWorkerWorkProgram.Substitute) [Var 0;Zero;Var 1;Var 3;Var 4;Var 5;Var 6] ltac:(cbn;lia) eq_refl (here _ _)) as WF end.
 cbn [nth] in ER,EN,ET,EU,EV,EW.
 unfold up in ET;rewrite binary_rename in ET.
 eapply (apply_introduce _ _ _ _ _ _ _ _ _ (Var 0) (Var 6));[exact ER|exact EW|].
 eapply ArithmeticFactTransport.transport;[|exact WF].
 split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[exact EN|split;[eapply binary_second;exact ET|split;[exact EU|split;[exact EV|split;[apply eq_reflexivity|exact tt]]]]]]].
Defined.
Definition apply_work G P r n A B U v w (HM:derives G (conditions P))
 (HF:derives G (worked P ArithmeticWorkerWorkProgram.Apply [r;n;binary TLam A B;U;v] w)) : derives G (apply_view P r n A B U v w).
Proof.
 pose proof (ArithmeticWorkerWorkInversion.apply_invert G TLam (work_bound P) (source_table P) (Succ (source_bound P)) (work_table P) (Succ (work_bound P)) r n (ArithmeticTreeCodes.pair_term A B) U v w (work_model G P HM) HF) as HV.
 eapply ArithmeticRelativeHornCases.run;[|exact HV];split;[apply apply_branch|exact tt].
Defined.
Definition sub_value P r n B U v w F wr:=And (Eq (Succ wr) w) (And (ArithmeticHereditaryFacts.fact (source_table P) (Succ (source_bound P)) ArithmeticHereditaryProgram.Push [Zero;n;U;F]) (worked P ArithmeticWorkerWorkProgram.Replace [r;n;F;B;v] wr)).
Definition sub_view P r n B U v w:=exists_block 2 (work_bound P)
 (sub_value (up_parameters 2 P) (up 2 r) (up 2 n) (up 2 B) (up 2 U) (up 2 v) (up 2 w) (Var 1) (Var 0)).
Lemma sub_value_rename P r n B U v w F wr rho : rename_formula rho (sub_value P r n B U v w F wr)=
 sub_value (rename_parameters rho P) (rename_term rho r) (rename_term rho n) (rename_term rho B) (rename_term rho U) (rename_term rho v) (rename_term rho w) (rename_term rho F) (rename_term rho wr).
Proof. unfold sub_value;cbn [rename_formula];rewrite !worked_rename,ArithmeticHereditaryFacts.fact_rename.
 reflexivity. Qed.
Lemma sub_value_subst P r n B U v w F wr rho : subst_formula rho (sub_value P r n B U v w F wr)=
 sub_value (subst_parameters rho P) (subst_term rho r) (subst_term rho n) (subst_term rho B) (subst_term rho U) (subst_term rho v) (subst_term rho w) (subst_term rho F) (subst_term rho wr).
Proof. unfold sub_value;cbn [subst_formula];rewrite !worked_subst.
 unfold ArithmeticHereditaryFacts.fact;rewrite ArithmeticCheckerFacts.fact_subst.
 reflexivity. Qed.
Lemma sub_view_rename P r n B U v w rho : rename_formula rho (sub_view P r n B U v w)=
 sub_view (rename_parameters rho P) (rename_term rho r) (rename_term rho n) (rename_term rho B) (rename_term rho U) (rename_term rho v) (rename_term rho w).
Proof. unfold sub_view;rewrite block_rename,sub_value_rename,up_parameters_rename,!up_rename;cbn [rename_term];reflexivity. Qed.
Definition sub_introduce G P r n B U v w F wr
 (EW:derives G (Eq (Succ wr) w))
 (HP:derives G (ArithmeticHereditaryFacts.fact (source_table P) (Succ (source_bound P)) ArithmeticHereditaryProgram.Push [Zero;n;U;F]))
 (HF:derives G (worked P ArithmeticWorkerWorkProgram.Replace [r;n;F;B;v] wr)) : derives G (sub_view P r n B U v w).
Proof.
 unfold sub_view;eapply (ArithmeticWitnessAssignments.witnesses _ 2 _ _ (fun i=>match i with 0=>wr|_=>F end)).
 - intros [|[|i]] HI;try lia;apply reflects.
   + exact (field_bound G (work_table P) (Succ (work_bound P)) (ArithmeticWorkerWorkProgram.slot ArithmeticWorkerWorkProgram.Replace) [r;n;F;B;v;wr] 5 HF).
   + exact (field_bound G (work_table P) (Succ (work_bound P)) (ArithmeticWorkerWorkProgram.slot ArithmeticWorkerWorkProgram.Replace) [r;n;F;B;v;wr] 2 HF).
 - rewrite sub_value_subst,parameters_assign,!assign_up;cbn [subst_term].
   apply and_intro;[assumption|apply and_intro;assumption].
Defined.
Definition sub_branch G P r n B U v w :
 branch ArithmeticWorkerWorkProgram.substitute G (work_bound P) (source_table P) (Succ (source_bound P)) (work_table P) (Succ (work_bound P))
 (ArithmeticWorkerWorkProgram.query ArithmeticWorkerWorkProgram.Substitute [r;Zero;n;B;U;v] w) (sub_view P r n B U v w).
Proof.
 unfold branch;change (derives
 (matrix ArithmeticWorkerWorkProgram.substitute (source_table P) (Succ (source_bound P)) (work_table P) (Succ (work_bound P))
 (ArithmeticWorkerWorkProgram.query ArithmeticWorkerWorkProgram.Substitute [r;Zero;n;B;U;v] w)::context 8 (work_bound P) G)
 (ArithmeticQuantifierBlocks.raise 8 (sub_view P r n B U v w))).
 unfold ArithmeticQuantifierBlocks.raise;rewrite sub_view_rename.
 match goal with |-derives ?K _=>pose proof (argument K ArithmeticWorkerWorkProgram.substitute (source_table P) (Succ (source_bound P)) (work_table P) (Succ (work_bound P))
 (ArithmeticWorkerWorkProgram.slot ArithmeticWorkerWorkProgram.Substitute) [Var 0;Var 1;Var 2;Var 3;Var 4;Var 5;Succ (Var 7)] [r;Zero;n;B;U;v;w] 0 eq_refl (here _ _)) as ER end.
 match goal with |-derives ?K _=>pose proof (argument K ArithmeticWorkerWorkProgram.substitute (source_table P) (Succ (source_bound P)) (work_table P) (Succ (work_bound P))
 (ArithmeticWorkerWorkProgram.slot ArithmeticWorkerWorkProgram.Substitute) [Var 0;Var 1;Var 2;Var 3;Var 4;Var 5;Succ (Var 7)] [r;Zero;n;B;U;v;w] 1 eq_refl (here _ _)) as EZ end.
 match goal with |-derives ?K _=>pose proof (argument K ArithmeticWorkerWorkProgram.substitute (source_table P) (Succ (source_bound P)) (work_table P) (Succ (work_bound P))
 (ArithmeticWorkerWorkProgram.slot ArithmeticWorkerWorkProgram.Substitute) [Var 0;Var 1;Var 2;Var 3;Var 4;Var 5;Succ (Var 7)] [r;Zero;n;B;U;v;w] 2 eq_refl (here _ _)) as EN end.
 match goal with |-derives ?K _=>pose proof (argument K ArithmeticWorkerWorkProgram.substitute (source_table P) (Succ (source_bound P)) (work_table P) (Succ (work_bound P))
 (ArithmeticWorkerWorkProgram.slot ArithmeticWorkerWorkProgram.Substitute) [Var 0;Var 1;Var 2;Var 3;Var 4;Var 5;Succ (Var 7)] [r;Zero;n;B;U;v;w] 3 eq_refl (here _ _)) as EB end.
 match goal with |-derives ?K _=>pose proof (argument K ArithmeticWorkerWorkProgram.substitute (source_table P) (Succ (source_bound P)) (work_table P) (Succ (work_bound P))
 (ArithmeticWorkerWorkProgram.slot ArithmeticWorkerWorkProgram.Substitute) [Var 0;Var 1;Var 2;Var 3;Var 4;Var 5;Succ (Var 7)] [r;Zero;n;B;U;v;w] 4 eq_refl (here _ _)) as EU end.
 match goal with |-derives ?K _=>pose proof (argument K ArithmeticWorkerWorkProgram.substitute (source_table P) (Succ (source_bound P)) (work_table P) (Succ (work_bound P))
 (ArithmeticWorkerWorkProgram.slot ArithmeticWorkerWorkProgram.Substitute) [Var 0;Var 1;Var 2;Var 3;Var 4;Var 5;Succ (Var 7)] [r;Zero;n;B;U;v;w] 5 eq_refl (here _ _)) as EV end.
 match goal with |-derives ?K _=>pose proof (argument K ArithmeticWorkerWorkProgram.substitute (source_table P) (Succ (source_bound P)) (work_table P) (Succ (work_bound P))
 (ArithmeticWorkerWorkProgram.slot ArithmeticWorkerWorkProgram.Substitute) [Var 0;Var 1;Var 2;Var 3;Var 4;Var 5;Succ (Var 7)] [r;Zero;n;B;U;v;w] 6 eq_refl (here _ _)) as EW end.
 match goal with |-derives ?K _=>pose proof (recursive_premise K ArithmeticWorkerWorkProgram.substitute (source_table P) (Succ (source_bound P)) (work_table P) (Succ (work_bound P))
 (ArithmeticWorkerWorkProgram.query ArithmeticWorkerWorkProgram.Substitute [r;Zero;n;B;U;v] w) 0 (ArithmeticWorkerWorkProgram.slot ArithmeticWorkerWorkProgram.Replace) [Var 0;Add (Var 1) (Var 2);Var 6;Var 3;Var 5;Var 7] ltac:(cbn;lia) eq_refl (here _ _)) as WF end.
 match goal with |-derives ?K _=>pose proof (external_premise K ArithmeticWorkerWorkProgram.substitute (source_table P) (Succ (source_bound P)) (work_table P) (Succ (work_bound P))
 (ArithmeticWorkerWorkProgram.query ArithmeticWorkerWorkProgram.Substitute [r;Zero;n;B;U;v] w) 1 (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.Push) [Var 1;Var 2;Var 4;Var 6] ltac:(cbn;lia) eq_refl (here _ _)) as HP end.
 cbn [nth] in ER,EZ,EN,EB,EU,EV,EW.
 eapply (sub_introduce _ _ _ _ _ _ _ _ (Var 6) (Var 7));[exact EW| |].
 - eapply ArithmeticFactTransport.transport;[|exact HP].
   split;[exact EZ|split;[exact EN|split;[exact EU|split;[apply eq_reflexivity|exact tt]]]].
 - eapply ArithmeticFactTransport.transport;[|exact WF].
   split;[exact ER|split;[|split;[apply eq_reflexivity|split;[exact EB|split;[exact EV|split;[apply eq_reflexivity|exact tt]]]]]].
   eapply transitivity;[apply addition;[exact EZ|exact EN]|apply ArithmeticAdditionOrder.left_zero].
Defined.
Definition sub_work G P r n B U v w (HM:derives G (conditions P))
 (HF:derives G (worked P ArithmeticWorkerWorkProgram.Substitute [r;Zero;n;B;U;v] w)) : derives G (sub_view P r n B U v w).
Proof.
 eapply ArithmeticWorkerWorkFacts.cases;[|exact (work_model G P HM)|exact HF].
 split;[apply sub_branch|exact tt].
Defined.
End ArithmeticJointReadbackBetaView.
Print Assumptions ArithmeticJointReadbackBetaView.apply_work.
Print Assumptions ArithmeticJointReadbackBetaView.sub_work.
