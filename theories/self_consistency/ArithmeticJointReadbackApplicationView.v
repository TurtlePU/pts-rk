(** Extract the three actual counted calls in application replacement. *)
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
Module ArithmeticJointReadbackApplicationView.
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
Definition work_value P r n F N U v w vi vj wi wj wk:=And
 (Eq (Succ (Add (Add wi wj) wk)) w)
 (And (worked P ArithmeticWorkerWorkProgram.Replace [r;n;F;N;vi] wi)
 (And (worked P ArithmeticWorkerWorkProgram.Replace [r;n;F;U;vj] wj)
 (worked P ArithmeticWorkerWorkProgram.Apply [r;n;vi;vj;v] wk))).
Definition work_view P r n F N U v w:=exists_block 5 (work_bound P)
 (work_value (up_parameters 5 P) (up 5 r) (up 5 n) (up 5 F) (up 5 N) (up 5 U) (up 5 v) (up 5 w)
 (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)).
Lemma work_value_rename P r n F N U v w vi vj wi wj wk rho : rename_formula rho
 (work_value P r n F N U v w vi vj wi wj wk)=work_value (rename_parameters rho P)
 (rename_term rho r) (rename_term rho n) (rename_term rho F) (rename_term rho N) (rename_term rho U)
 (rename_term rho v) (rename_term rho w) (rename_term rho vi) (rename_term rho vj)
 (rename_term rho wi) (rename_term rho wj) (rename_term rho wk).
Proof. unfold work_value;cbn [rename_formula];rewrite !worked_rename;reflexivity. Qed.
Lemma work_value_subst P r n F N U v w vi vj wi wj wk rho : subst_formula rho
 (work_value P r n F N U v w vi vj wi wj wk)=work_value (subst_parameters rho P)
 (subst_term rho r) (subst_term rho n) (subst_term rho F) (subst_term rho N) (subst_term rho U)
 (subst_term rho v) (subst_term rho w) (subst_term rho vi) (subst_term rho vj)
 (subst_term rho wi) (subst_term rho wj) (subst_term rho wk).
Proof. unfold work_value;cbn [subst_formula];rewrite !worked_subst;reflexivity. Qed.
Lemma work_view_rename P r n F N U v w rho : rename_formula rho (work_view P r n F N U v w)=
 work_view (rename_parameters rho P) (rename_term rho r) (rename_term rho n) (rename_term rho F)
 (rename_term rho N) (rename_term rho U) (rename_term rho v) (rename_term rho w).
Proof. unfold work_view;rewrite block_rename,work_value_rename,up_parameters_rename,!up_rename;cbn [rename_term];reflexivity. Qed.
Definition work_introduce G P r n F N U v w vi vj wi wj wk
 (EW:derives G (Eq (Succ (Add (Add wi wj) wk)) w))
 (WT:derives G (worked P ArithmeticWorkerWorkProgram.Replace [r;n;F;N;vi] wi))
 (WU:derives G (worked P ArithmeticWorkerWorkProgram.Replace [r;n;F;U;vj] wj))
 (WK:derives G (worked P ArithmeticWorkerWorkProgram.Apply [r;n;vi;vj;v] wk)) :
 derives G (work_view P r n F N U v w).
Proof.
 unfold work_view;eapply (ArithmeticWitnessAssignments.witnesses _ 5 _ _ (fun i=>match i with 0=>wk|1=>wj|2=>wi|3=>vj|_=>vi end)).
 - intros [|[|[|[|[|i]]]]] HI;try lia;apply reflects.
   + exact (field_bound G (work_table P) (Succ (work_bound P)) (ArithmeticWorkerWorkProgram.slot ArithmeticWorkerWorkProgram.Apply) [r;n;vi;vj;v;wk] 5 WK).
   + exact (field_bound G (work_table P) (Succ (work_bound P)) (ArithmeticWorkerWorkProgram.slot ArithmeticWorkerWorkProgram.Replace) [r;n;F;U;vj;wj] 5 WU).
   + exact (field_bound G (work_table P) (Succ (work_bound P)) (ArithmeticWorkerWorkProgram.slot ArithmeticWorkerWorkProgram.Replace) [r;n;F;N;vi;wi] 5 WT).
   + exact (field_bound G (work_table P) (Succ (work_bound P)) (ArithmeticWorkerWorkProgram.slot ArithmeticWorkerWorkProgram.Replace) [r;n;F;U;vj;wj] 4 WU).
   + exact (field_bound G (work_table P) (Succ (work_bound P)) (ArithmeticWorkerWorkProgram.slot ArithmeticWorkerWorkProgram.Replace) [r;n;F;N;vi;wi] 4 WT).
 - rewrite work_value_subst,parameters_assign,!assign_up;cbn [subst_term].
   apply and_intro;[exact EW|apply and_intro;[exact WT|apply and_intro;assumption]].
Defined.
Definition work_branch G P r n F N U v w :
 branch ArithmeticWorkerWorkProgram.replace_application G (work_bound P) (source_table P) (Succ (source_bound P))
 (work_table P) (Succ (work_bound P))
 (ArithmeticWorkerWorkProgram.query ArithmeticWorkerWorkProgram.Replace [r;n;F;binary TApp N U;v] w)
 (work_view P r n F N U v w).
Proof.
 unfold branch;change (derives
 (matrix ArithmeticWorkerWorkProgram.replace_application (source_table P) (Succ (source_bound P)) (work_table P) (Succ (work_bound P))
 (ArithmeticWorkerWorkProgram.query ArithmeticWorkerWorkProgram.Replace [r;n;F;binary TApp N U;v] w)::context 11 (work_bound P) G)
 (ArithmeticQuantifierBlocks.raise 11 (work_view P r n F N U v w))).
 unfold ArithmeticQuantifierBlocks.raise;rewrite work_view_rename.
 match goal with |-derives ?K _=>pose proof (argument K ArithmeticWorkerWorkProgram.replace_application (source_table P) (Succ (source_bound P)) (work_table P) (Succ (work_bound P))
 (ArithmeticWorkerWorkProgram.slot ArithmeticWorkerWorkProgram.Replace) [Var 0;Var 1;Var 2;binary TApp (Var 3) (Var 4);Var 7;Succ (Add (Add (Var 8) (Var 9)) (Var 10))] [r;n;F;binary TApp N U;v;w] 0 eq_refl (here _ _)) as ER end.
 match goal with |-derives ?K _=>pose proof (argument K ArithmeticWorkerWorkProgram.replace_application (source_table P) (Succ (source_bound P)) (work_table P) (Succ (work_bound P))
 (ArithmeticWorkerWorkProgram.slot ArithmeticWorkerWorkProgram.Replace) [Var 0;Var 1;Var 2;binary TApp (Var 3) (Var 4);Var 7;Succ (Add (Add (Var 8) (Var 9)) (Var 10))] [r;n;F;binary TApp N U;v;w] 1 eq_refl (here _ _)) as EN end.
 match goal with |-derives ?K _=>pose proof (argument K ArithmeticWorkerWorkProgram.replace_application (source_table P) (Succ (source_bound P)) (work_table P) (Succ (work_bound P))
 (ArithmeticWorkerWorkProgram.slot ArithmeticWorkerWorkProgram.Replace) [Var 0;Var 1;Var 2;binary TApp (Var 3) (Var 4);Var 7;Succ (Add (Add (Var 8) (Var 9)) (Var 10))] [r;n;F;binary TApp N U;v;w] 2 eq_refl (here _ _)) as EF end.
 match goal with |-derives ?K _=>pose proof (argument K ArithmeticWorkerWorkProgram.replace_application (source_table P) (Succ (source_bound P)) (work_table P) (Succ (work_bound P))
 (ArithmeticWorkerWorkProgram.slot ArithmeticWorkerWorkProgram.Replace) [Var 0;Var 1;Var 2;binary TApp (Var 3) (Var 4);Var 7;Succ (Add (Add (Var 8) (Var 9)) (Var 10))] [r;n;F;binary TApp N U;v;w] 3 eq_refl (here _ _)) as ET end.
 match goal with |-derives ?K _=>pose proof (argument K ArithmeticWorkerWorkProgram.replace_application (source_table P) (Succ (source_bound P)) (work_table P) (Succ (work_bound P))
 (ArithmeticWorkerWorkProgram.slot ArithmeticWorkerWorkProgram.Replace) [Var 0;Var 1;Var 2;binary TApp (Var 3) (Var 4);Var 7;Succ (Add (Add (Var 8) (Var 9)) (Var 10))] [r;n;F;binary TApp N U;v;w] 4 eq_refl (here _ _)) as EV end.
 match goal with |-derives ?K _=>pose proof (argument K ArithmeticWorkerWorkProgram.replace_application (source_table P) (Succ (source_bound P)) (work_table P) (Succ (work_bound P))
 (ArithmeticWorkerWorkProgram.slot ArithmeticWorkerWorkProgram.Replace) [Var 0;Var 1;Var 2;binary TApp (Var 3) (Var 4);Var 7;Succ (Add (Add (Var 8) (Var 9)) (Var 10))] [r;n;F;binary TApp N U;v;w] 5 eq_refl (here _ _)) as EW end.
 match goal with |-derives ?K _=>pose proof (recursive_premise K ArithmeticWorkerWorkProgram.replace_application (source_table P) (Succ (source_bound P)) (work_table P) (Succ (work_bound P))
 (ArithmeticWorkerWorkProgram.query ArithmeticWorkerWorkProgram.Replace [r;n;F;binary TApp N U;v] w) 0 (ArithmeticWorkerWorkProgram.slot ArithmeticWorkerWorkProgram.Replace) [Var 0;Var 1;Var 2;Var 3;Var 5;Var 8] ltac:(cbn;lia) eq_refl (here _ _)) as WT end.
 match goal with |-derives ?K _=>pose proof (recursive_premise K ArithmeticWorkerWorkProgram.replace_application (source_table P) (Succ (source_bound P)) (work_table P) (Succ (work_bound P))
 (ArithmeticWorkerWorkProgram.query ArithmeticWorkerWorkProgram.Replace [r;n;F;binary TApp N U;v] w) 1 (ArithmeticWorkerWorkProgram.slot ArithmeticWorkerWorkProgram.Replace) [Var 0;Var 1;Var 2;Var 4;Var 6;Var 9] ltac:(cbn;lia) eq_refl (here _ _)) as WU end.
 match goal with |-derives ?K _=>pose proof (recursive_premise K ArithmeticWorkerWorkProgram.replace_application (source_table P) (Succ (source_bound P)) (work_table P) (Succ (work_bound P))
 (ArithmeticWorkerWorkProgram.query ArithmeticWorkerWorkProgram.Replace [r;n;F;binary TApp N U;v] w) 2 (ArithmeticWorkerWorkProgram.slot ArithmeticWorkerWorkProgram.Apply) [Var 0;Var 1;Var 5;Var 6;Var 7;Var 10] ltac:(cbn;lia) eq_refl (here _ _)) as WK end.
 cbn [nth] in ER,EN,EF,ET,EV,EW;unfold up in ET;rewrite binary_rename in ET.
 eapply (work_introduce _ _ _ _ _ _ _ _ _ (Var 5) (Var 6) (Var 8) (Var 9) (Var 10));[exact EW| | |].
 - eapply ArithmeticFactTransport.transport;[|exact WT].
   split;[exact ER|split;[exact EN|split;[exact EF|split;[eapply binary_first;exact ET|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]]]]].
 - eapply ArithmeticFactTransport.transport;[|exact WU].
   split;[exact ER|split;[exact EN|split;[exact EF|split;[eapply binary_second;exact ET|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]]]]].
 - eapply ArithmeticFactTransport.transport;[|exact WK].
   split;[exact ER|split;[exact EN|split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[exact EV|split;[apply eq_reflexivity|exact tt]]]]]].
Defined.
Definition application_work G P r n F N U v w (HM:derives G (conditions P))
 (HF:derives G (worked P ArithmeticWorkerWorkProgram.Replace [r;n;F;binary TApp N U;v] w)) :
 derives G (work_view P r n F N U v w).
Proof.
 pose proof (ArithmeticWorkerWorkInversion.replace_invert G TApp (work_bound P) (source_table P)
 (Succ (source_bound P)) (work_table P) (Succ (work_bound P)) r n F (ArithmeticTreeCodes.pair_term N U) v w (work_model G P HM) HF) as HV.
 eapply ArithmeticRelativeHornCases.run;[|exact HV];split;[apply work_branch|exact tt].
Defined.
Definition read_value P k t u c d N U:=And
 (ArithmeticNormalizedFacts.fact (normal_table P) (Succ (normal_bound P)) ArithmeticNormalizedProgram.ReadA [k;t;c;N])
 (ArithmeticNormalizedFacts.fact (normal_table P) (Succ (normal_bound P)) ArithmeticNormalizedProgram.ReadN [k;u;d;U]).
Lemma read_value_rename P k t u c d N U rho : rename_formula rho (read_value P k t u c d N U)=
 read_value (rename_parameters rho P) (rename_term rho k) (rename_term rho t) (rename_term rho u)
 (rename_term rho c) (rename_term rho d) (rename_term rho N) (rename_term rho U).
Proof. unfold read_value;cbn [rename_formula];rewrite !ArithmeticNormalizedFacts.fact_rename;reflexivity. Qed.
Definition read_branch G P k t u c d N U :
 branch (ArithmeticReadbackNodeCases.clause AppNode) G (normal_bound P) (syntax_table P) (Succ (syntax_bound P))
 (normal_table P) (Succ (normal_bound P))
 (ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.ReadA
 [k;binary (tag AppNode) t u;binary (ArithmeticReadbackNodeCases.certificate_tag AppNode) c d;binary (tag AppNode) N U])
 (read_value P k t u c d N U).
Proof.
 unfold branch;rewrite ArithmeticReadbackNodeCases.local_size;unfold ArithmeticQuantifierBlocks.raise;rewrite read_value_rename.
 match goal with |-derives ?K _=>pose proof (argument K (ArithmeticReadbackNodeCases.clause AppNode) (syntax_table P) (Succ (syntax_bound P)) (normal_table P) (Succ (normal_bound P))
 (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.ReadA) (ArithmeticReadbackNodeCases.arguments AppNode) [k;binary (tag AppNode) t u;binary (ArithmeticReadbackNodeCases.certificate_tag AppNode) c d;binary (tag AppNode) N U] 0 eq_refl (here _ _)) as EN end.
 match goal with |-derives ?K _=>pose proof (argument K (ArithmeticReadbackNodeCases.clause AppNode) (syntax_table P) (Succ (syntax_bound P)) (normal_table P) (Succ (normal_bound P))
 (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.ReadA) (ArithmeticReadbackNodeCases.arguments AppNode) [k;binary (tag AppNode) t u;binary (ArithmeticReadbackNodeCases.certificate_tag AppNode) c d;binary (tag AppNode) N U] 1 eq_refl (here _ _)) as ET end.
 match goal with |-derives ?K _=>pose proof (argument K (ArithmeticReadbackNodeCases.clause AppNode) (syntax_table P) (Succ (syntax_bound P)) (normal_table P) (Succ (normal_bound P))
 (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.ReadA) (ArithmeticReadbackNodeCases.arguments AppNode) [k;binary (tag AppNode) t u;binary (ArithmeticReadbackNodeCases.certificate_tag AppNode) c d;binary (tag AppNode) N U] 2 eq_refl (here _ _)) as EC end.
 match goal with |-derives ?K _=>pose proof (argument K (ArithmeticReadbackNodeCases.clause AppNode) (syntax_table P) (Succ (syntax_bound P)) (normal_table P) (Succ (normal_bound P))
 (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.ReadA) (ArithmeticReadbackNodeCases.arguments AppNode) [k;binary (tag AppNode) t u;binary (ArithmeticReadbackNodeCases.certificate_tag AppNode) c d;binary (tag AppNode) N U] 3 eq_refl (here _ _)) as EV end.
 match goal with |-derives ?K _=>
 pose proof (ArithmeticReadbackNodeCases.first_premise K AppNode (syntax_table P) (Succ (syntax_bound P)) (normal_table P) (Succ (normal_bound P)) (ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.ReadA [k;binary (tag AppNode) t u;binary (ArithmeticReadbackNodeCases.certificate_tag AppNode) c d;binary (tag AppNode) N U]) (here _ _)) as RT;
 pose proof (ArithmeticReadbackNodeCases.second_premise K AppNode (syntax_table P) (Succ (syntax_bound P)) (normal_table P) (Succ (normal_bound P)) (ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.ReadA [k;binary (tag AppNode) t u;binary (ArithmeticReadbackNodeCases.certificate_tag AppNode) c d;binary (tag AppNode) N U]) (here _ _)) as RU end.
 cbn [ArithmeticReadbackNodeCases.arguments nth] in EN,ET,EC,EV;
 rewrite ArithmeticReadbackNodeCases.local_size in EN,ET,EC,EV.
 unfold up in ET,EC,EV;rewrite binary_rename in ET,EC,EV.
 apply and_intro.
 - eapply ArithmeticFactTransport.transport;[|exact RT].
   split;[exact EN|split;[eapply binary_first;exact ET|split;[eapply binary_first;exact EC|split;[eapply binary_first;exact EV|exact tt]]]].
 - eapply ArithmeticFactTransport.transport;[|exact RU].
   split;[exact EN|split;[eapply binary_second;exact ET|split;[eapply binary_second;exact EC|split;[eapply binary_second;exact EV|exact tt]]]].
Defined.
Definition application_read G P k t u c d N U (HM:derives G (conditions P))
 (HF:derives G (ArithmeticNormalizedFacts.fact (normal_table P) (Succ (normal_bound P)) ArithmeticNormalizedProgram.ReadA
 [k;binary TApp t u;binary TApp c d;binary TApp N U])) :
 derives G (read_value P k t u c d N U).
Proof.
 pose proof (ArithmeticNormalizedInversion.atomic_invert G TApp (normal_bound P) (syntax_table P) (Succ (syntax_bound P)) (normal_table P) (Succ (normal_bound P)) k (ArithmeticTreeCodes.pair_term t u) (binary TApp c d) (binary TApp N U) (normal_model G P HM) HF) as HV.
 eapply ArithmeticRelativeHornCases.run;[|exact HV];split;[apply read_branch|exact tt].
Defined.
End ArithmeticJointReadbackApplicationView.
Print Assumptions ArithmeticJointReadbackApplicationView.application_work.
Print Assumptions ArithmeticJointReadbackApplicationView.application_read.
