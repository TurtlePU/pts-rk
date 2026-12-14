(** Fixed models for mass-supported environment shifting. Only actual
    models and numeric capacities are premises. The environment length is
    the bounded induction parameter; no finite support graph is introduced. *)
From Stdlib Require Import Lists.List Lia.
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
From PTSrk.SelfConsistency Require Import ArithmeticScopeModelRecovery ArithmeticScopeCarrier ArithmeticSubstitutionModelRecovery ArithmeticShapeModelRecovery ArithmeticTermNodesRecovery.
From PTSrk.SelfConsistency Require Import ArithmeticJointReadbackCapacities ArithmeticJointReadback ArithmeticFiniteSetActions ArithmeticHornModelSubstitution ArithmeticNeutralTraceSetup ArithmeticOriginalModelExistence ArithmeticNormalizedModelExistence.
Module ArithmeticJointReadbackModelSyntax.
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

Import ArithmeticJointReadbackCapacities.ArithmeticJointReadbackCapacities.
Definition table_capacity b:=ArithmeticFiniteSetActions.capacity (Succ b).
Lemma table_capacity_rename b rho : rename_term rho (table_capacity b)=table_capacity (rename_term rho b).
Proof. reflexivity. Qed.
Lemma table_capacity_subst b rho : subst_term rho (table_capacity b)=table_capacity (subst_term rho b).
Proof. reflexivity. Qed.
Definition storage B V M D C K A E:=total [table_capacity (original_size B M C K A E);table_capacity (carrier C);table_capacity (normal_size V C K E);table_capacity M;table_capacity D;table_capacity (map_size M K E);table_capacity (map_size M K E);table_capacity (count_size B V M C K A E);table_capacity (list_size M K A E)].
Definition models B V M D C K A E R H T S J Z U N L:=And (ArithmeticCheckerFacts.model (original_size B M C K A E) R (Succ (original_size B M C K A E))) (And (ArithmeticCertificateMassProgram.model (carrier C) H) (And (ArithmeticNormalizedFacts.model (normal_size V C K E) R (Succ (original_size B M C K A E)) T (Succ (normal_size V C K E))) (And (ArithmeticHereditaryFacts.model M R (Succ (original_size B M C K A E)) S (Succ M)) (And (ArithmeticWorkerWorkFacts.model D S (Succ M) J (Succ D)) (And (ArithmeticHereditaryFacts.model (map_size M K E) R (Succ (original_size B M C K A E)) Z (Succ (map_size M K E))) (And (ArithmeticRawReplacementProgram.model (map_size M K E) R (Succ (original_size B M C K A E)) U (Succ (map_size M K E))) (And (ArithmeticTermNodesProgram.model (count_size B V M C K A E) N) (And (ArithmeticEnvironmentNodesProgram.model (list_size M K A E) (count_size B V M C K A E) N L) (Eq Zero Zero))))))))).
Lemma storage_rename B V M D C K A E rho : rename_term rho (storage B V M D C K A E)=storage (rename_term rho B) (rename_term rho V) (rename_term rho M) (rename_term rho D) (rename_term rho C) (rename_term rho K) (rename_term rho A) (rename_term rho E).
Proof. unfold storage;rewrite total_rename;cbn [map];rewrite !table_capacity_rename;rewrite !original_size_rename,!normal_size_rename,!map_size_rename,!count_size_rename,!list_size_rename,!ArithmeticReadbackMassCarrier.carrier_rename;reflexivity. Qed.
Lemma models_rename B V M D C K A E R H T S J Z U N L rho : rename_formula rho (models B V M D C K A E R H T S J Z U N L)=models (rename_term rho B) (rename_term rho V) (rename_term rho M) (rename_term rho D) (rename_term rho C) (rename_term rho K) (rename_term rho A) (rename_term rho E) (rename_term rho R) (rename_term rho H) (rename_term rho T) (rename_term rho S) (rename_term rho J) (rename_term rho Z) (rename_term rho U) (rename_term rho N) (rename_term rho L).
Proof. unfold models;cbn [rename_formula];rewrite !ArithmeticCheckerFacts.model_rename,!ArithmeticCertificateMassProgram.model_rename,!ArithmeticNormalizedFacts.model_rename,!ArithmeticHereditaryFacts.model_rename,!ArithmeticWorkerWorkFacts.model_rename,!ArithmeticRawReplacementProgram.model_rename,!ArithmeticTermNodesProgram.model_rename,!ArithmeticEnvironmentNodesProgram.model_rename;cbn [rename_term];rewrite !original_size_rename,!normal_size_rename,!map_size_rename,!count_size_rename,!list_size_rename,!ArithmeticReadbackMassCarrier.carrier_rename;reflexivity. Qed.
Lemma storage_subst B V M D C K A E rho : subst_term rho (storage B V M D C K A E)=storage (subst_term rho B) (subst_term rho V) (subst_term rho M) (subst_term rho D) (subst_term rho C) (subst_term rho K) (subst_term rho A) (subst_term rho E).
Proof. unfold storage;rewrite total_subst;cbn [map];rewrite !table_capacity_subst;rewrite !original_size_subst,!normal_size_subst,!map_size_subst,!count_size_subst,!list_size_subst,!ArithmeticReadbackMassCarrier.carrier_subst;reflexivity. Qed.
Lemma models_subst B V M D C K A E R H T S J Z U N L rho : subst_formula rho (models B V M D C K A E R H T S J Z U N L)=models (subst_term rho B) (subst_term rho V) (subst_term rho M) (subst_term rho D) (subst_term rho C) (subst_term rho K) (subst_term rho A) (subst_term rho E) (subst_term rho R) (subst_term rho H) (subst_term rho T) (subst_term rho S) (subst_term rho J) (subst_term rho Z) (subst_term rho U) (subst_term rho N) (subst_term rho L).
Proof. unfold models;cbn [subst_formula];rewrite !ArithmeticHornModelSubstitution.original_model_subst,!ArithmeticCertificateMassProgram.model_subst,!ArithmeticNeutralTraceSetup.normalized_subst,!ArithmeticHornModelSubstitution.hereditary_model_subst,!ArithmeticWorkerWorkFacts.model_subst,!ArithmeticRawReplacementProgram.model_subst,!ArithmeticTermNodesProgram.model_subst,!ArithmeticEnvironmentNodesProgram.model_subst;cbn [subst_term];rewrite !original_size_subst,!normal_size_subst,!map_size_subst,!count_size_subst,!list_size_subst,!ArithmeticReadbackMassCarrier.carrier_subst;reflexivity. Qed.
Definition package B V M D C K A E:=exists_block 9 (storage B V M D C K A E)
 (models (up 9 B) (up 9 V) (up 9 M) (up 9 D) (up 9 C) (up 9 K) (up 9 A) (up 9 E) (Var 8) (Var 7) (Var 6) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)).
Lemma package_rename B V M D C K A E rho : rename_formula rho (package B V M D C K A E)=package (rename_term rho B) (rename_term rho V) (rename_term rho M) (rename_term rho D) (rename_term rho C) (rename_term rho K) (rename_term rho A) (rename_term rho E).
Proof. unfold package;rewrite block_rename,storage_rename,models_rename,!up_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Definition ready G B V M D C K A E R H T S J Z U N L (HM:derives G (models B V M D C K A E R H T S J Z U N L)) : derives G (conditions (instance B V M D C K A E H R T S J Z U N L)).
Proof.
 eapply ArithmeticJointReadbackCapacities.ready.
 - eapply and_left;do 1 eapply and_right;exact HM.
 - eapply and_left;do 0 eapply and_right;exact HM.
 - eapply and_left;do 2 eapply and_right;exact HM.
 - eapply and_left;do 3 eapply and_right;exact HM.
 - eapply and_left;do 4 eapply and_right;exact HM.
 - eapply and_left;do 5 eapply and_right;exact HM.
 - eapply and_left;do 6 eapply and_right;exact HM.
 - eapply and_left;do 7 eapply and_right;exact HM.
 - eapply and_left;do 8 eapply and_right;exact HM.
Defined.
Definition theorem G B V M D C K A E R H T S J Z U N L (HM:derives G (models B V M D C K A E R H T S J Z U N L)) : derives G (All (ArithmeticJointReadbackSyntax.property (instance B V M D C K A E H R T S J Z U N L))).
Proof. apply ArithmeticJointReadback.all_joint;exact (ready G B V M D C K A E R H T S J Z U N L HM). Defined.
End ArithmeticJointReadbackModelSyntax.
Print Assumptions ArithmeticJointReadbackModelSyntax.theorem.
