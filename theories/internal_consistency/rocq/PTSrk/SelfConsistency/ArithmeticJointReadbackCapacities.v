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
Module ArithmeticJointReadbackCapacities.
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

Definition total (xs:list term):=fold_right Add Zero xs.
Definition component G xs i (HI:i<length xs) : derives G (Le (nth i xs Zero) (total xs)).
Proof.
 revert i HI;induction xs as [|u xs IH];intros i HI;[cbn in HI;lia|].
 destruct i as [|i];cbn [nth].
 - apply ArithmeticAdditionCancellation.extend_right.
 - eapply transitive;[apply IH;cbn in HI;lia|apply ArithmeticDigitBounds.extend_left].
Defined.
Lemma total_rename xs rho : rename_term rho (total xs)=total (map (rename_term rho) xs).
Proof. unfold total;induction xs;cbn [fold_right map rename_term];[reflexivity|rewrite IHxs;reflexivity]. Qed.
Lemma total_subst xs rho : subst_term rho (total xs)=total (map (subst_term rho) xs).
Proof. unfold total;induction xs;cbn [fold_right map subst_term];[reflexivity|rewrite IHxs;reflexivity]. Qed.
Lemma replacement_scope_subst K E rho : subst_term rho (ArithmeticReplacementCodeSetup.scope_head K K E)=ArithmeticReplacementCodeSetup.scope_head (subst_term rho K) (subst_term rho K) (subst_term rho E).
Proof. unfold ArithmeticReplacementCodeSetup.scope_head,ArithmeticHereditaryProgram.query;rewrite invoke_subst;reflexivity. Qed.
Lemma projection_head_subst L rho : subst_term rho (ArithmeticReadbackSupportProjection.head_limit L)=ArithmeticReadbackSupportProjection.head_limit (subst_term rho L).
Proof. unfold ArithmeticReadbackSupportProjection.head_limit,ArithmeticHereditaryProgram.query;rewrite invoke_subst;reflexivity. Qed.
Lemma weak_original_subst L rho : subst_term rho (ArithmeticRecoveredRawWeak.original_capacity L)=ArithmeticRecoveredRawWeak.original_capacity (subst_term rho L).
Proof. unfold ArithmeticRecoveredRawWeak.original_capacity;cbn [subst_term];rewrite ArithmeticScopeModelRecovery.capacity_subst,ArithmeticScopeCarrier.scope_limit_subst,ArithmeticSubstitutionModelRecovery.size_subst;reflexivity. Qed.
Lemma weak_normal_subst L D rho : subst_term rho (ArithmeticRecoveredRawWeak.normal_capacity L D)=ArithmeticRecoveredRawWeak.normal_capacity (subst_term rho L) (subst_term rho D).
Proof. unfold ArithmeticRecoveredRawWeak.normal_capacity,ArithmeticNormalizedProgram.query;cbn [subst_term];rewrite ArithmeticShapeModelRecovery.limit_subst,invoke_subst;reflexivity. Qed.
Definition data_limit K E:=Add K (Exp E).
Definition map_size M K E:=total [M;ArithmeticReplacementCodeSetup.scope_head K K E;
 ArithmeticUniformRawReplacement.size (Add (Exp E) (Add K K));
 ArithmeticReadbackSupportProjection.head_limit (data_limit K E)].
Definition original_size B M C K A E:=total [B;
 invoke Scope [map_size M K E;map_size M K E];
 ArithmeticNumericEnvelopes.head_limit (Add K (Exp A));
 ArithmeticNumericEnvelopes.head_limit (Add (Add K (Exp A)) (Exp A));
 ArithmeticSubstitutionCodeSetup.scope_head (Add K (Exp A)) E;
 ArithmeticReadbackRecoveryBounds.destination (data_limit K E) (code_limit C);
 ArithmeticRecoveredRawWeak.original_capacity (data_limit K E)].
Definition normal_size V C K E:=total [V;
 ArithmeticReadbackRecoveryBounds.normal (data_limit K E) (code_limit C);
 ArithmeticRecoveredRawWeak.normal_capacity (data_limit K E) (code_limit C);
 ArithmeticReadbackMassQueries.normal_limit C (data_limit K E)].
Definition count_size B V M C K A E:=total [
 ArithmeticTermNodesProgram.query (Add (original_size B M C K A E) (map_size M K E)) (Exp A);
 ArithmeticTermNodesBounds.limit (original_size B M C K A E);
 ArithmeticTermNodesProgram.query (Add (original_size B M C K A E) (normal_size V C K E)) (Exp A)].
Definition list_size M K A E:=ArithmeticEnvironmentNodesProgram.query (Exp A) (map_size M K E).
Definition code_rate K A:=total [
 ArithmeticReadbackRawReserve.replacement_rate (ArithmeticReplacementCodeBudget.lift_cost (Exp A) (Add K (Exp A)) K) (Exp A);
 ArithmeticReadbackRawReserve.replacement_rate (ArithmeticSubstitutionCodeSetup.cost (Add K (Exp A)) (Exp A)) (Exp A)].
Definition instance B V M D C K A E H R T S J Z U N L:=JointReadbackParameters C H
 (original_size B M C K A E) R (normal_size V C K E) T M S D J
 (map_size M K E) Z U (count_size B V M C K A E) N (list_size M K A E) L K A E (code_rate K A).
Lemma data_limit_rename K E rho : rename_term rho (data_limit K E)=data_limit (rename_term rho K) (rename_term rho E).
Proof. reflexivity. Qed.
Lemma data_limit_subst K E rho : subst_term rho (data_limit K E)=data_limit (subst_term rho K) (subst_term rho E).
Proof. reflexivity. Qed.
Lemma map_size_rename M K E rho : rename_term rho (map_size M K E)=map_size (rename_term rho M) (rename_term rho K) (rename_term rho E).
Proof. unfold map_size;rewrite ?total_rename;cbn [map rename_term];rewrite !ArithmeticReplacementCodeSetup.scope_head_rename,!ArithmeticUniformRawReplacement.size_rename,!ArithmeticReadbackSupportProjection.head_limit_rename,!data_limit_rename;reflexivity. Qed.
Lemma map_size_subst M K E rho : subst_term rho (map_size M K E)=map_size (subst_term rho M) (subst_term rho K) (subst_term rho E).
Proof. unfold map_size;rewrite ?total_subst;cbn [map subst_term];rewrite !replacement_scope_subst,!ArithmeticUniformRawReplacement.size_subst,!projection_head_subst,!data_limit_subst;reflexivity. Qed.
Lemma original_size_rename B M C K A E rho : rename_term rho (original_size B M C K A E)=original_size (rename_term rho B) (rename_term rho M) (rename_term rho C) (rename_term rho K) (rename_term rho A) (rename_term rho E).
Proof. unfold original_size;rewrite ?total_rename;cbn [map rename_term];rewrite invoke_rename;cbn [map rename_term];rewrite !ArithmeticNumericEnvelopes.head_limit_rename,!ArithmeticSubstitutionCodeSetup.scope_head_rename,!ArithmeticReadbackRecoveryBounds.destination_rename,!ArithmeticRecoveredRawWeak.original_capacity_rename,!map_size_rename,!data_limit_rename;reflexivity. Qed.
Lemma original_size_subst B M C K A E rho : subst_term rho (original_size B M C K A E)=original_size (subst_term rho B) (subst_term rho M) (subst_term rho C) (subst_term rho K) (subst_term rho A) (subst_term rho E).
Proof. unfold original_size;rewrite ?total_subst;cbn [map subst_term];rewrite invoke_subst;cbn [map subst_term];rewrite !ArithmeticNumericEnvelopes.head_limit_subst,!ArithmeticSubstitutionCodeSetup.scope_head_subst,!ArithmeticReadbackRecoveryBounds.destination_subst,!weak_original_subst,!map_size_subst,!data_limit_subst;reflexivity. Qed.
Lemma normal_size_rename V C K E rho : rename_term rho (normal_size V C K E)=normal_size (rename_term rho V) (rename_term rho C) (rename_term rho K) (rename_term rho E).
Proof. unfold normal_size;rewrite ?total_rename;cbn [map rename_term];rewrite !ArithmeticReadbackRecoveryBounds.normal_rename,!ArithmeticRecoveredRawWeak.normal_capacity_rename,!ArithmeticReadbackMassQueries.normal_limit_rename,!data_limit_rename;reflexivity. Qed.
Lemma normal_size_subst V C K E rho : subst_term rho (normal_size V C K E)=normal_size (subst_term rho V) (subst_term rho C) (subst_term rho K) (subst_term rho E).
Proof. unfold normal_size;rewrite ?total_subst;cbn [map subst_term];rewrite !ArithmeticReadbackRecoveryBounds.normal_subst,!weak_normal_subst,!ArithmeticReadbackMassQueries.normal_limit_subst,!data_limit_subst;reflexivity. Qed.
Lemma count_size_rename B V M C K A E rho : rename_term rho (count_size B V M C K A E)=count_size (rename_term rho B) (rename_term rho V) (rename_term rho M) (rename_term rho C) (rename_term rho K) (rename_term rho A) (rename_term rho E).
Proof. unfold count_size;rewrite ?total_rename;cbn [map rename_term];rewrite !ArithmeticTermNodesRecovery.query_rename,!ArithmeticTermNodesBounds.limit_rename;cbn [rename_term];rewrite !original_size_rename,!normal_size_rename,!map_size_rename;reflexivity. Qed.
Lemma count_size_subst B V M C K A E rho : subst_term rho (count_size B V M C K A E)=count_size (subst_term rho B) (subst_term rho V) (subst_term rho M) (subst_term rho C) (subst_term rho K) (subst_term rho A) (subst_term rho E).
Proof. unfold count_size;rewrite ?total_subst;cbn [map subst_term];rewrite !ArithmeticTermNodesRecovery.query_subst,!ArithmeticTermNodesBounds.limit_subst;cbn [subst_term];rewrite !original_size_subst,!normal_size_subst,!map_size_subst;reflexivity. Qed.
Lemma list_size_rename M K A E rho : rename_term rho (list_size M K A E)=list_size (rename_term rho M) (rename_term rho K) (rename_term rho A) (rename_term rho E).
Proof. unfold list_size;rewrite ?total_rename;cbn [map rename_term];rewrite !ArithmeticEnvironmentNodesProgram.query_rename,!map_size_rename;reflexivity. Qed.
Lemma list_size_subst M K A E rho : subst_term rho (list_size M K A E)=list_size (subst_term rho M) (subst_term rho K) (subst_term rho A) (subst_term rho E).
Proof. unfold list_size;rewrite ?total_subst;cbn [map subst_term];rewrite !ArithmeticEnvironmentNodesProgram.query_subst,!map_size_subst;reflexivity. Qed.
Lemma code_rate_rename K A rho : rename_term rho (code_rate K A)=code_rate (rename_term rho K) (rename_term rho A).
Proof. reflexivity. Qed.
Lemma code_rate_subst K A rho : subst_term rho (code_rate K A)=code_rate (subst_term rho K) (subst_term rho A).
Proof. reflexivity. Qed.
Lemma instance_rename B V M D C K A E H R T S J Z U N L rho : rename_parameters rho (instance B V M D C K A E H R T S J Z U N L)=instance (rename_term rho B) (rename_term rho V) (rename_term rho M) (rename_term rho D) (rename_term rho C) (rename_term rho K) (rename_term rho A) (rename_term rho E) (rename_term rho H) (rename_term rho R) (rename_term rho T) (rename_term rho S) (rename_term rho J) (rename_term rho Z) (rename_term rho U) (rename_term rho N) (rename_term rho L).
Proof. unfold instance,rename_parameters,map_parameters;cbn [mass_resource mass_table syntax_bound syntax_table normal_bound normal_table source_bound source_table work_bound work_table map_bound map_table raw_table count_bound count_table list_bound list_table context_limit count_log code_log rate];rewrite !original_size_rename,!normal_size_rename,!map_size_rename,!count_size_rename,!list_size_rename,!code_rate_rename;reflexivity. Qed.
Lemma instance_subst B V M D C K A E H R T S J Z U N L rho : subst_parameters rho (instance B V M D C K A E H R T S J Z U N L)=instance (subst_term rho B) (subst_term rho V) (subst_term rho M) (subst_term rho D) (subst_term rho C) (subst_term rho K) (subst_term rho A) (subst_term rho E) (subst_term rho H) (subst_term rho R) (subst_term rho T) (subst_term rho S) (subst_term rho J) (subst_term rho Z) (subst_term rho U) (subst_term rho N) (subst_term rho L).
Proof. unfold instance,subst_parameters,map_parameters;cbn [mass_resource mass_table syntax_bound syntax_table normal_bound normal_table source_bound source_table work_bound work_table map_bound map_table raw_table count_bound count_table list_bound list_table context_limit count_log code_log rate];rewrite !original_size_subst,!normal_size_subst,!map_size_subst,!count_size_subst,!list_size_subst,!code_rate_subst;reflexivity. Qed.
Ltac pick_component:=cbv beta iota zeta delta [ArithmeticJointReadbackSetup.environment_frame ArithmeticJointReadbackSetup.nodes ArithmeticJointReadbackSetup.contexts ArithmeticJointReadbackSetup.endpoint ArithmeticJointReadbackSetup.raw_cost data_limit ArithmeticReplacementCodeSetup.cost ArithmeticWeakTargetNodesSyntax.query mass_resource mass_table syntax_bound syntax_table normal_bound normal_table source_bound source_table work_bound work_table map_bound map_table raw_table count_bound count_table list_bound list_table context_limit count_log code_log rate ArithmeticEnvironmentNodesSetup.syntax_bound ArithmeticEnvironmentNodesSetup.syntax_table ArithmeticEnvironmentNodesSetup.raw_bound ArithmeticEnvironmentNodesSetup.raw_table ArithmeticEnvironmentNodesSetup.node_bound ArithmeticEnvironmentNodesSetup.node_table ArithmeticEnvironmentNodesSetup.list_bound ArithmeticEnvironmentNodesSetup.list_table ArithmeticEnvironmentNodesSetup.entry_bound];lazymatch goal with
 | |-derives ?G (Le ?t (total ?xs))=>
   let rec find ys i:=lazymatch ys with
   | ?y::?ys=>tryif constr_eq t y then exact (component G xs i ltac:(cbn;lia)) else let j:=constr:(Datatypes.S i) in find ys j
   end in let z:=constr:(O) in find xs z
 end.
Definition ready G B V M D C K A E H R T S J Z U N L
 (MH:derives G (ArithmeticCertificateMassProgram.model (carrier C) H))
 (MR:derives G (ArithmeticCheckerFacts.model (original_size B M C K A E) R (Succ (original_size B M C K A E))))
 (MT:derives G (ArithmeticNormalizedFacts.model (normal_size V C K E) R (Succ (original_size B M C K A E)) T (Succ (normal_size V C K E))))
 (MS:derives G (ArithmeticHereditaryFacts.model M R (Succ (original_size B M C K A E)) S (Succ M)))
 (MJ:derives G (ArithmeticWorkerWorkFacts.model D S (Succ M) J (Succ D)))
 (MZ:derives G (ArithmeticHereditaryFacts.model (map_size M K E) R (Succ (original_size B M C K A E)) Z (Succ (map_size M K E))))
 (MU:derives G (ArithmeticRawReplacementProgram.model (map_size M K E) R (Succ (original_size B M C K A E)) U (Succ (map_size M K E))))
 (MN:derives G (ArithmeticTermNodesProgram.model (count_size B V M C K A E) N))
 (ML:derives G (ArithmeticEnvironmentNodesProgram.model (list_size M K A E) (count_size B V M C K A E) N L)) :
 derives G (conditions (instance B V M D C K A E H R T S J Z U N L)).
Proof.
 unfold conditions,instance;cbn [ArithmeticJointReadbackSetup.environment_frame ArithmeticJointReadbackSetup.nodes ArithmeticJointReadbackSetup.contexts ArithmeticJointReadbackSetup.endpoint ArithmeticJointReadbackSetup.raw_cost mass_resource mass_table syntax_bound syntax_table normal_bound normal_table source_bound source_table work_bound work_table map_bound map_table raw_table count_bound count_table list_bound list_table context_limit count_log code_log rate].
 apply and_intro;[exact MH|].
 apply and_intro.
 - unfold ArithmeticReplacementCodeSetup.models,ArithmeticReplacementCodeSetup.worker,ArithmeticEnvironmentNodesSetup.conditions;
   cbn [ArithmeticEnvironmentNodesSetup.syntax_bound ArithmeticEnvironmentNodesSetup.syntax_table ArithmeticEnvironmentNodesSetup.raw_bound ArithmeticEnvironmentNodesSetup.raw_table ArithmeticEnvironmentNodesSetup.node_bound ArithmeticEnvironmentNodesSetup.node_table ArithmeticEnvironmentNodesSetup.list_bound ArithmeticEnvironmentNodesSetup.list_table ArithmeticEnvironmentNodesSetup.entry_bound].
   apply and_intro.
   + apply and_intro;[exact MR|]. apply and_intro;[exact MU|]. apply and_intro;[exact MN|]. apply and_intro;[exact ML|].
     apply and_intro;[apply reflexive|]. apply and_intro;[unfold count_size;pick_component|apply ArithmeticDigitBounds.positive].
   + apply and_intro;[exact MZ|]. apply and_intro;[unfold original_size;pick_component|].
     apply and_intro;[unfold original_size;pick_component|unfold map_size;pick_component].
 - apply and_intro;[exact MT|]. apply and_intro;[exact MS|]. apply and_intro;[exact MJ|].
   apply and_intro.
   + unfold ArithmeticSubstitutionCodeSetup.models.
     apply and_intro;[exact MR|]. apply and_intro;[exact MN|].
     apply and_intro;[unfold original_size;pick_component|].
     apply and_intro;[unfold original_size;pick_component|].
     unfold ArithmeticSubstitutionCodeSetup.node_head.
     eapply (transitive G _ (ArithmeticTermNodesProgram.query (Add (original_size B M C K A E) (map_size M K E)) (Exp A)) _);[apply ArithmeticShiftNodesSyntax.query_monotone;[apply ArithmeticAdditionCancellation.extend_right|apply reflexive]|].
     unfold count_size;pick_component.
   + apply and_intro;[unfold ArithmeticWeakTargetNodesSyntax.capacity,count_size;pick_component|].
     apply and_intro;[unfold map_size;pick_component|].
     apply and_intro;[unfold count_size;pick_component|].
     apply and_intro;[unfold map_size;pick_component|].
     apply and_intro;[unfold map_size;pick_component|].
     apply and_intro;[unfold original_size;pick_component|].
     apply and_intro;[unfold normal_size;pick_component|].
     apply and_intro;[unfold original_size;pick_component|].
     apply and_intro;[unfold normal_size;pick_component|].
     apply and_intro;[unfold normal_size;pick_component|].
     apply and_intro;[unfold code_rate;pick_component|].
     apply and_intro;[unfold code_rate;pick_component|apply eq_reflexivity].
Defined.
End ArithmeticJointReadbackCapacities.
Print Assumptions ArithmeticJointReadbackCapacities.ready.
