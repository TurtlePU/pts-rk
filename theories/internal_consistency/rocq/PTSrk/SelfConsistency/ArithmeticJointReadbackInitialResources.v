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
From PTSrk.SelfConsistency Require Import ArithmeticRawExponentBudget ArithmeticMultiplicationOrder ArithmeticProductComparison.
Module ArithmeticJointReadbackInitialResources.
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
Definition fuel Q W:=bound (ArithmeticReadbackMassResources.logarithm Q) W (Succ Q).
Definition seed_count M Q:=Succ (Add M Q).
Definition count_budget M Q W:=ArithmeticReadbackRawReserve.load (Succ Zero) (seed_count M Q) (fuel Q W).
Definition context_budget M Q W:=Add Q (Mul (fuel Q W) (Exp (count_budget M Q W))).
Definition seed_code M Q W:=Add (ArithmeticNumericEnvelopes.ambient (Add M (context_budget M Q W))) (ArithmeticNumericEnvelopes.ambient Q).
Definition code_budget M Q W:=ArithmeticReadbackRawReserve.load
 (code_rate (context_budget M Q W) (count_budget M Q W)) (Succ (seed_code M Q W)) (fuel Q W).
Definition mass_budget Q W:=Mul (ArithmeticReadbackMassResources.logarithm Q) (degree W).
Definition initial_instance B V M D Q W H R T S J Z U N L:=instance B V M D
 (mass_budget Q W) (context_budget M Q W) (count_budget M Q W) (code_budget M Q W) H R T S J Z U N L.
Lemma fuel_rename Q W rho : rename_term rho (fuel Q W)=fuel (rename_term rho Q) (rename_term rho W).
Proof. unfold fuel;cbn [rename_term];rewrite !bound_rename,!ArithmeticReadbackMassResources.logarithm_rename;cbn [rename_term];rewrite ?context_budget_rename,?count_budget_rename,?seed_code_rename,?fuel_rename;reflexivity. Qed.
Lemma fuel_subst Q W rho : subst_term rho (fuel Q W)=fuel (subst_term rho Q) (subst_term rho W).
Proof. unfold fuel;cbn [subst_term];rewrite !bound_subst,!ArithmeticReadbackMassResources.logarithm_subst;cbn [subst_term];rewrite ?context_budget_subst,?count_budget_subst,?seed_code_subst,?fuel_subst;reflexivity. Qed.
Lemma seed_count_rename M Q rho : rename_term rho (seed_count M Q)=seed_count (rename_term rho M) (rename_term rho Q).
Proof. reflexivity. Qed.
Lemma seed_count_subst M Q rho : subst_term rho (seed_count M Q)=seed_count (subst_term rho M) (subst_term rho Q).
Proof. reflexivity. Qed.
Lemma count_budget_rename M Q W rho : rename_term rho (count_budget M Q W)=count_budget (rename_term rho M) (rename_term rho Q) (rename_term rho W).
Proof. unfold count_budget;cbn [rename_term];rewrite !ArithmeticReadbackRawReserve.load_rename,!seed_count_rename,!fuel_rename;cbn [rename_term];rewrite ?context_budget_rename,?count_budget_rename,?seed_code_rename,?fuel_rename;reflexivity. Qed.
Lemma count_budget_subst M Q W rho : subst_term rho (count_budget M Q W)=count_budget (subst_term rho M) (subst_term rho Q) (subst_term rho W).
Proof. unfold count_budget;cbn [subst_term];rewrite !ArithmeticReadbackRawReserve.load_subst,!seed_count_subst,!fuel_subst;cbn [subst_term];rewrite ?context_budget_subst,?count_budget_subst,?seed_code_subst,?fuel_subst;reflexivity. Qed.
Lemma context_budget_rename M Q W rho : rename_term rho (context_budget M Q W)=context_budget (rename_term rho M) (rename_term rho Q) (rename_term rho W).
Proof. unfold context_budget;cbn [rename_term];rewrite !fuel_rename,!count_budget_rename;cbn [rename_term];rewrite ?context_budget_rename,?count_budget_rename,?seed_code_rename,?fuel_rename;reflexivity. Qed.
Lemma context_budget_subst M Q W rho : subst_term rho (context_budget M Q W)=context_budget (subst_term rho M) (subst_term rho Q) (subst_term rho W).
Proof. unfold context_budget;cbn [subst_term];rewrite !fuel_subst,!count_budget_subst;cbn [subst_term];rewrite ?context_budget_subst,?count_budget_subst,?seed_code_subst,?fuel_subst;reflexivity. Qed.
Lemma seed_code_rename M Q W rho : rename_term rho (seed_code M Q W)=seed_code (rename_term rho M) (rename_term rho Q) (rename_term rho W).
Proof. unfold seed_code;cbn [rename_term];unfold ArithmeticNumericEnvelopes.ambient,ArithmeticNumericEnvelopes.exponent;cbn [rename_term];rewrite !context_budget_rename;cbn [rename_term];rewrite ?context_budget_rename,?count_budget_rename,?seed_code_rename,?fuel_rename;reflexivity. Qed.
Lemma seed_code_subst M Q W rho : subst_term rho (seed_code M Q W)=seed_code (subst_term rho M) (subst_term rho Q) (subst_term rho W).
Proof. unfold seed_code;cbn [subst_term];unfold ArithmeticNumericEnvelopes.ambient,ArithmeticNumericEnvelopes.exponent;cbn [subst_term];rewrite !context_budget_subst;cbn [subst_term];rewrite ?context_budget_subst,?count_budget_subst,?seed_code_subst,?fuel_subst;reflexivity. Qed.
Lemma code_budget_rename M Q W rho : rename_term rho (code_budget M Q W)=code_budget (rename_term rho M) (rename_term rho Q) (rename_term rho W).
Proof. unfold code_budget;cbn [rename_term];rewrite ArithmeticReadbackRawReserve.load_rename;cbn [rename_term];rewrite !code_rate_rename,!context_budget_rename,!count_budget_rename,!seed_code_rename,!fuel_rename;cbn [rename_term];rewrite ?context_budget_rename,?count_budget_rename,?seed_code_rename,?fuel_rename;reflexivity. Qed.
Lemma code_budget_subst M Q W rho : subst_term rho (code_budget M Q W)=code_budget (subst_term rho M) (subst_term rho Q) (subst_term rho W).
Proof. unfold code_budget;cbn [subst_term];rewrite ArithmeticReadbackRawReserve.load_subst;cbn [subst_term];rewrite !code_rate_subst,!context_budget_subst,!count_budget_subst,!seed_code_subst,!fuel_subst;cbn [subst_term];rewrite ?context_budget_subst,?count_budget_subst,?seed_code_subst,?fuel_subst;reflexivity. Qed.
Lemma mass_budget_rename Q W rho : rename_term rho (mass_budget Q W)=mass_budget (rename_term rho Q) (rename_term rho W).
Proof. unfold mass_budget;cbn [rename_term];rewrite !ArithmeticReadbackMassResources.logarithm_rename,!ArithmeticReadbackMassDegree.degree_rename;cbn [rename_term];rewrite ?context_budget_rename,?count_budget_rename,?seed_code_rename,?fuel_rename;reflexivity. Qed.
Lemma mass_budget_subst Q W rho : subst_term rho (mass_budget Q W)=mass_budget (subst_term rho Q) (subst_term rho W).
Proof. unfold mass_budget;cbn [subst_term];rewrite !ArithmeticReadbackMassResources.logarithm_subst,!ArithmeticReadbackMassDegree.degree_subst;cbn [subst_term];rewrite ?context_budget_subst,?count_budget_subst,?seed_code_subst,?fuel_subst;reflexivity. Qed.
Lemma initial_instance_rename B V M D Q W H R T S J Z U N L rho : rename_parameters rho (initial_instance B V M D Q W H R T S J Z U N L)=initial_instance (rename_term rho B) (rename_term rho V) (rename_term rho M) (rename_term rho D) (rename_term rho Q) (rename_term rho W) (rename_term rho H) (rename_term rho R) (rename_term rho T) (rename_term rho S) (rename_term rho J) (rename_term rho Z) (rename_term rho U) (rename_term rho N) (rename_term rho L).
Proof. unfold initial_instance;rewrite instance_rename,!mass_budget_rename,!context_budget_rename,!count_budget_rename,!code_budget_rename;reflexivity. Qed.
Lemma initial_instance_subst B V M D Q W H R T S J Z U N L rho : subst_parameters rho (initial_instance B V M D Q W H R T S J Z U N L)=initial_instance (subst_term rho B) (subst_term rho V) (subst_term rho M) (subst_term rho D) (subst_term rho Q) (subst_term rho W) (subst_term rho H) (subst_term rho R) (subst_term rho T) (subst_term rho S) (subst_term rho J) (subst_term rho Z) (subst_term rho U) (subst_term rho N) (subst_term rho L).
Proof. unfold initial_instance;rewrite instance_subst,!mass_budget_subst,!context_budget_subst,!count_budget_subst,!code_budget_subst;reflexivity. Qed.
Definition fuel_bound G Q W w s (HW:derives G (Le w W)) (HS:derives G (Le s (Succ Q))) :
 derives G (Le (bound (ArithmeticReadbackMassResources.logarithm Q) w s) (fuel Q W)).
Proof. apply bound_monotone;[apply reflexive|exact HW|exact HS]. Defined.
Definition seed_envelope G M Q W t (HT:derives G (Le t Q)) :
 derives G (ArithmeticPairEnvelope.envelope (seed_code M Q W) t).
Proof.
 eapply ArithmeticCallEnvelope.enlarge;[apply ArithmeticDigitBounds.extend_left|].
 eapply ArithmeticRawExponentBudget.code_smaller;[exact HT|apply ArithmeticNumericEnvelopes.value_envelope].
Defined.
Definition ready G B V M D Q W H R T S J Z U N L w s n k
 (HW:derives G (Le w W)) (HS:derives G (Le s (Succ Q)))
 (HN:derives G (Le n Q)) (HK:derives G (Le k Q)) :
 derives G (common (initial_instance B V M D Q W H R T S J Z U N L)
 (ArithmeticReadbackMassResources.logarithm Q) w s (seed_count M Q) (seed_code M Q W) n k).
Proof.
 pose proof (fuel_bound G Q W w s HW HS) as HF.
 unfold common,initial_instance,instance.
 cbv beta iota zeta delta [mass_resource mass_table syntax_bound syntax_table normal_bound normal_table source_bound source_table work_bound work_table map_bound map_table raw_table count_bound count_table list_bound list_table context_limit count_log code_log rate ArithmeticJointReadbackSetup.nodes].
 apply and_intro;[apply ArithmeticReadbackMassResources.logarithm_floor|].
 apply and_intro;[eapply transitive;[exact HS|apply ArithmeticReadbackMassResources.logarithm_input,reflexive]|].
 apply and_intro;[apply ArithmeticMultiplicationOrder.right_monotone,ArithmeticReadbackMassDegree.monotone;exact HW|].
 apply and_intro;[unfold seed_count;apply successor_monotone,ArithmeticOrderDeductions.zero|].
 apply and_intro.
 - eapply transitive;[|apply ArithmeticExponentLaws.lower].
   apply successor_monotone,successor_right,ArithmeticAdditionCancellation.extend_right.
 - apply and_intro;[apply ArithmeticAdditionCancellation.extend_right|].
   apply and_intro;[unfold ArithmeticReadbackRawReserve.reserve,count_budget;apply ArithmeticReadbackRawReserve.monotone;[apply reflexive|exact HF]|].
   apply and_intro;[unfold ArithmeticReadbackRawReserve.reserve,code_budget;apply ArithmeticReadbackRawReserve.monotone;[apply reflexive|exact HF]|].
   apply and_intro;[unfold context_budget;apply ArithmeticAdditionOrder.monotone;[exact HN|apply ArithmeticProductComparison.left_monotone;exact HF]|].
   apply and_intro;[unfold context_budget;apply ArithmeticAdditionOrder.monotone;[exact HK|apply ArithmeticProductComparison.left_monotone;exact HF]|apply eq_reflexivity].
Defined.
End ArithmeticJointReadbackInitialResources.
Print Assumptions ArithmeticJointReadbackInitialResources.ready.
Print Assumptions ArithmeticJointReadbackInitialResources.seed_envelope.
