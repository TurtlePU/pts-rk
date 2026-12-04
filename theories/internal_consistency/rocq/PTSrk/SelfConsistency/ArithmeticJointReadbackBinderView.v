(** Extract both counted replacement calls and the actual shifted source
    environment from the original annotated-binder worker clause. *)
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
Module ArithmeticJointReadbackBinderView.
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
Definition work_value P lam r n F N U v w vi vj Q wi wj:=And
 (Eq v (binary (tag (node lam)) vi vj))
 (And (Eq (Succ (Add wi wj)) w)
 (And (worked P ArithmeticWorkerWorkProgram.Replace [r;n;F;N;vi] wi)
 (And (worked P ArithmeticWorkerWorkProgram.Replace [r;Succ n;lifted Q;U;vj] wj)
 (ArithmeticHereditaryFacts.fact (source_table P) (Succ (source_bound P)) ArithmeticHereditaryProgram.EnvShift [F;Q])))).
Definition work_view P lam r n F N U v w:=exists_block 5 (work_bound P)
 (work_value (up_parameters 5 P) lam (up 5 r) (up 5 n) (up 5 F) (up 5 N) (up 5 U) (up 5 v) (up 5 w)
 (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)).
Lemma work_value_rename P lam r n F N U v w vi vj Q wi wj rho : rename_formula rho
 (work_value P lam r n F N U v w vi vj Q wi wj)=work_value (rename_parameters rho P) lam
 (rename_term rho r) (rename_term rho n) (rename_term rho F) (rename_term rho N) (rename_term rho U)
 (rename_term rho v) (rename_term rho w) (rename_term rho vi) (rename_term rho vj) (rename_term rho Q)
 (rename_term rho wi) (rename_term rho wj).
Proof. unfold work_value;cbn [rename_formula];rewrite binary_rename,!worked_rename,ArithmeticHereditaryFacts.fact_rename;
 cbn [map rename_term];rewrite lifted_rename;reflexivity. Qed.
Lemma work_value_subst P lam r n F N U v w vi vj Q wi wj rho : subst_formula rho
 (work_value P lam r n F N U v w vi vj Q wi wj)=work_value (subst_parameters rho P) lam
 (subst_term rho r) (subst_term rho n) (subst_term rho F) (subst_term rho N) (subst_term rho U)
 (subst_term rho v) (subst_term rho w) (subst_term rho vi) (subst_term rho vj) (subst_term rho Q)
 (subst_term rho wi) (subst_term rho wj).
Proof. unfold work_value;cbn [subst_formula];rewrite !worked_subst;
 unfold ArithmeticHereditaryFacts.fact;rewrite ArithmeticCheckerFacts.fact_subst;destruct lam;reflexivity. Qed.
Lemma work_view_rename P lam r n F N U v w rho : rename_formula rho (work_view P lam r n F N U v w)=
 work_view (rename_parameters rho P) lam (rename_term rho r) (rename_term rho n) (rename_term rho F)
 (rename_term rho N) (rename_term rho U) (rename_term rho v) (rename_term rho w).
Proof. unfold work_view;rewrite block_rename,work_value_rename,up_parameters_rename,!up_rename;cbn [rename_term];reflexivity. Qed.
Definition work_introduce G P lam r n F N U v w vi vj Q wi wj
 (EV:derives G (Eq v (binary (tag (node lam)) vi vj)))
 (EW:derives G (Eq (Succ (Add wi wj)) w))
 (WT:derives G (worked P ArithmeticWorkerWorkProgram.Replace [r;n;F;N;vi] wi))
 (WU:derives G (worked P ArithmeticWorkerWorkProgram.Replace [r;Succ n;lifted Q;U;vj] wj))
 (MQ:derives G (ArithmeticHereditaryFacts.fact (source_table P) (Succ (source_bound P)) ArithmeticHereditaryProgram.EnvShift [F;Q])) :
 derives G (work_view P lam r n F N U v w).
Proof.
 unfold work_view;eapply (ArithmeticWitnessAssignments.witnesses _ 5 _ _ (fun i=>match i with 0=>wj|1=>wi|2=>Q|3=>vj|_=>vi end)).
 - intros [|[|[|[|[|i]]]]] HI;try lia.
   + apply reflects;exact (field_bound G (work_table P) (Succ (work_bound P)) (ArithmeticWorkerWorkProgram.slot ArithmeticWorkerWorkProgram.Replace) [r;Succ n;lifted Q;U;vj;wj] 5 WU).
   + apply reflects;exact (field_bound G (work_table P) (Succ (work_bound P)) (ArithmeticWorkerWorkProgram.slot ArithmeticWorkerWorkProgram.Replace) [r;n;F;N;vi;wi] 5 WT).
   + eapply transitive;[apply forget_successor,first_bound|].
     apply reflects;exact (field_bound G (work_table P) (Succ (work_bound P)) (ArithmeticWorkerWorkProgram.slot ArithmeticWorkerWorkProgram.Replace) [r;Succ n;lifted Q;U;vj;wj] 2 WU).
   + apply reflects;exact (field_bound G (work_table P) (Succ (work_bound P)) (ArithmeticWorkerWorkProgram.slot ArithmeticWorkerWorkProgram.Replace) [r;Succ n;lifted Q;U;vj;wj] 4 WU).
   + apply reflects;exact (field_bound G (work_table P) (Succ (work_bound P)) (ArithmeticWorkerWorkProgram.slot ArithmeticWorkerWorkProgram.Replace) [r;n;F;N;vi;wi] 4 WT).
 - rewrite work_value_subst,parameters_assign,!assign_up;cbn [subst_term].
   apply and_intro;[exact EV|apply and_intro;[exact EW|apply and_intro;[exact WT|apply and_intro;assumption]]].
Defined.
Definition work_branch G P lam r n F N U v w :
 branch (ArithmeticWorkerWorkProgram.replace_binder (tag (node lam))) G (work_bound P) (source_table P) (Succ (source_bound P))
 (work_table P) (Succ (work_bound P))
 (ArithmeticWorkerWorkProgram.query ArithmeticWorkerWorkProgram.Replace [r;n;F;binary (tag (node lam)) N U;v] w)
 (work_view P lam r n F N U v w).
Proof.
 unfold branch;unfold ArithmeticQuantifierBlocks.raise.
 replace (local_count (body (ArithmeticWorkerWorkProgram.replace_binder (tag (node lam))))) with 10 by (destruct lam;reflexivity).
 rewrite work_view_rename.
 match goal with |-derives ?K _=>pose proof (argument K (ArithmeticWorkerWorkProgram.replace_binder (tag (node lam))) (source_table P) (Succ (source_bound P)) (work_table P) (Succ (work_bound P))
 (ArithmeticWorkerWorkProgram.slot ArithmeticWorkerWorkProgram.Replace) [Var 0;Var 1;Var 2;binary (tag (node lam)) (Var 3) (Var 4);binary (tag (node lam)) (Var 5) (Var 6);Succ (Add (Var 8) (Var 9))] [r;n;F;binary (tag (node lam)) N U;v;w] 0 eq_refl (here _ _)) as ER end.
 match goal with |-derives ?K _=>pose proof (argument K (ArithmeticWorkerWorkProgram.replace_binder (tag (node lam))) (source_table P) (Succ (source_bound P)) (work_table P) (Succ (work_bound P))
 (ArithmeticWorkerWorkProgram.slot ArithmeticWorkerWorkProgram.Replace) [Var 0;Var 1;Var 2;binary (tag (node lam)) (Var 3) (Var 4);binary (tag (node lam)) (Var 5) (Var 6);Succ (Add (Var 8) (Var 9))] [r;n;F;binary (tag (node lam)) N U;v;w] 1 eq_refl (here _ _)) as EN end.
 match goal with |-derives ?K _=>pose proof (argument K (ArithmeticWorkerWorkProgram.replace_binder (tag (node lam))) (source_table P) (Succ (source_bound P)) (work_table P) (Succ (work_bound P))
 (ArithmeticWorkerWorkProgram.slot ArithmeticWorkerWorkProgram.Replace) [Var 0;Var 1;Var 2;binary (tag (node lam)) (Var 3) (Var 4);binary (tag (node lam)) (Var 5) (Var 6);Succ (Add (Var 8) (Var 9))] [r;n;F;binary (tag (node lam)) N U;v;w] 2 eq_refl (here _ _)) as EF end.
 match goal with |-derives ?K _=>pose proof (argument K (ArithmeticWorkerWorkProgram.replace_binder (tag (node lam))) (source_table P) (Succ (source_bound P)) (work_table P) (Succ (work_bound P))
 (ArithmeticWorkerWorkProgram.slot ArithmeticWorkerWorkProgram.Replace) [Var 0;Var 1;Var 2;binary (tag (node lam)) (Var 3) (Var 4);binary (tag (node lam)) (Var 5) (Var 6);Succ (Add (Var 8) (Var 9))] [r;n;F;binary (tag (node lam)) N U;v;w] 3 eq_refl (here _ _)) as ET end.
 match goal with |-derives ?K _=>pose proof (argument K (ArithmeticWorkerWorkProgram.replace_binder (tag (node lam))) (source_table P) (Succ (source_bound P)) (work_table P) (Succ (work_bound P))
 (ArithmeticWorkerWorkProgram.slot ArithmeticWorkerWorkProgram.Replace) [Var 0;Var 1;Var 2;binary (tag (node lam)) (Var 3) (Var 4);binary (tag (node lam)) (Var 5) (Var 6);Succ (Add (Var 8) (Var 9))] [r;n;F;binary (tag (node lam)) N U;v;w] 4 eq_refl (here _ _)) as EV end.
 match goal with |-derives ?K _=>pose proof (argument K (ArithmeticWorkerWorkProgram.replace_binder (tag (node lam))) (source_table P) (Succ (source_bound P)) (work_table P) (Succ (work_bound P))
 (ArithmeticWorkerWorkProgram.slot ArithmeticWorkerWorkProgram.Replace) [Var 0;Var 1;Var 2;binary (tag (node lam)) (Var 3) (Var 4);binary (tag (node lam)) (Var 5) (Var 6);Succ (Add (Var 8) (Var 9))] [r;n;F;binary (tag (node lam)) N U;v;w] 5 eq_refl (here _ _)) as EW end.
 match goal with |-derives ?K _=>pose proof (recursive_premise K (ArithmeticWorkerWorkProgram.replace_binder (tag (node lam))) (source_table P) (Succ (source_bound P)) (work_table P) (Succ (work_bound P))
 (ArithmeticWorkerWorkProgram.query ArithmeticWorkerWorkProgram.Replace [r;n;F;binary (tag (node lam)) N U;v] w) 0 (ArithmeticWorkerWorkProgram.slot ArithmeticWorkerWorkProgram.Replace) [Var 0;Var 1;Var 2;Var 3;Var 5;Var 8] ltac:(cbn;lia) eq_refl (here _ _)) as WT end.
 match goal with |-derives ?K _=>pose proof (recursive_premise K (ArithmeticWorkerWorkProgram.replace_binder (tag (node lam))) (source_table P) (Succ (source_bound P)) (work_table P) (Succ (work_bound P))
 (ArithmeticWorkerWorkProgram.query ArithmeticWorkerWorkProgram.Replace [r;n;F;binary (tag (node lam)) N U;v] w) 1 (ArithmeticWorkerWorkProgram.slot ArithmeticWorkerWorkProgram.Replace) [Var 0;Succ (Var 1);lifted (Var 7);Var 4;Var 6;Var 9] ltac:(cbn;lia) eq_refl (here _ _)) as WU end.
 match goal with |-derives ?K _=>pose proof (external_premise K (ArithmeticWorkerWorkProgram.replace_binder (tag (node lam))) (source_table P) (Succ (source_bound P)) (work_table P) (Succ (work_bound P))
 (ArithmeticWorkerWorkProgram.query ArithmeticWorkerWorkProgram.Replace [r;n;F;binary (tag (node lam)) N U;v] w) 1 (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.EnvShift) [Var 2;Var 7] ltac:(cbn;lia) eq_refl (here _ _)) as MQ end.
 cbn [nth] in ER,EN,EF,ET,EV,EW.
 replace (local_count (body (ArithmeticWorkerWorkProgram.replace_binder (tag (node lam))))) with 10 in ER,EN,EF,ET,EV,EW,WT,WU,MQ by (destruct lam;reflexivity).
 unfold up in ET;rewrite binary_rename in ET.
 eapply (work_introduce _ _ lam _ _ _ _ _ _ _ (Var 5) (Var 6) (Var 7) (Var 8) (Var 9));[apply symmetry;exact EV|exact EW| | |].
 - eapply ArithmeticFactTransport.transport;[|exact WT].
   split;[exact ER|split;[exact EN|split;[exact EF|split;[eapply binary_first;exact ET|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]]]]].
 - eapply ArithmeticFactTransport.transport;[|exact WU].
   split;[exact ER|split;[apply successor;exact EN|split;[apply eq_reflexivity|split;[eapply binary_second;exact ET|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]]]]].
 - eapply ArithmeticFactTransport.transport;[|exact MQ].
   split;[exact EF|split;[apply eq_reflexivity|exact tt]].
Defined.
Definition binder_work G P lam r n F N U v w (HM:derives G (conditions P))
 (HF:derives G (worked P ArithmeticWorkerWorkProgram.Replace [r;n;F;binary (tag (node lam)) N U;v] w)) :
 derives G (work_view P lam r n F N U v w).
Proof.
 pose proof (ArithmeticWorkerWorkInversion.replace_invert G (tag (node lam)) (work_bound P) (source_table P)
 (Succ (source_bound P)) (work_table P) (Succ (work_bound P)) r n F (ArithmeticTreeCodes.pair_term N U) v w (work_model G P HM) HF) as HV.
 destruct lam;eapply ArithmeticRelativeHornCases.run;[|exact HV| |exact HV];split;[apply (work_branch _ _ true)|exact tt|apply (work_branch _ _ false)|exact tt].
Defined.
End ArithmeticJointReadbackBinderView.
Print Assumptions ArithmeticJointReadbackBinderView.binder_work.
