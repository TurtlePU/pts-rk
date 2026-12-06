(** Fixed models for mass-supported environment shifting. Only actual
    models and numeric capacities are premises. The environment length is
    the bounded induction parameter; no finite support graph is introduced. *)
From Stdlib Require Import Lists.List Lia.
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
Module ArithmeticJointReadbackSetup.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticReadbackMassCarrier.ArithmeticReadbackMassCarrier ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticWitnessAssignments.ArithmeticWitnessAssignments StructuralCodes.
Import ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax
 ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases
 ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticFactTransport.ArithmeticFactTransport
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning
 ArithmeticReadbackSupportSyntax.ArithmeticReadbackSupportSyntax.
Import ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax.
Import ArithmeticInductionSyntax.ArithmeticInductionSyntax.
Record parameters:=JointReadbackParameters {
 mass_resource:term;
 mass_table:term;
 syntax_bound:term;
 syntax_table:term;
 normal_bound:term;
 normal_table:term;
 source_bound:term;
 source_table:term;
 work_bound:term;
 work_table:term;
 map_bound:term;
 map_table:term;
 raw_table:term;
 count_bound:term;
 count_table:term;
 list_bound:term;
 list_table:term;
 context_limit:term;
 count_log:term;
 code_log:term;
 rate:term
}.
Definition map_parameters (f:term->term) P:=JointReadbackParameters (f (mass_resource P)) (f (mass_table P)) (f (syntax_bound P)) (f (syntax_table P)) (f (normal_bound P)) (f (normal_table P)) (f (source_bound P)) (f (source_table P)) (f (work_bound P)) (f (work_table P)) (f (map_bound P)) (f (map_table P)) (f (raw_table P)) (f (count_bound P)) (f (count_table P)) (f (list_bound P)) (f (list_table P)) (f (context_limit P)) (f (count_log P)) (f (code_log P)) (f (rate P)).
Lemma map_parameters_ext P f g (H:forall t,f t=g t) : map_parameters f P=map_parameters g P.
Proof. destruct P;unfold map_parameters;cbn;repeat rewrite H;reflexivity. Qed.
Lemma map_parameters_compose P f g : map_parameters f (map_parameters g P)=map_parameters (fun t=>f (g t)) P.
Proof. destruct P;reflexivity. Qed.
Lemma map_parameters_identity P : map_parameters (fun t=>t) P=P.
Proof. destruct P;reflexivity. Qed.
Definition rename_parameters f:=map_parameters (rename_term f).
Definition subst_parameters f:=map_parameters (subst_term f).
Definition up_parameters n:=rename_parameters (fun i=>n+i).
Lemma up_parameters_rename n P f : rename_parameters (lift_many n f) (up_parameters n P)=up_parameters n (rename_parameters f P).
Proof. unfold up_parameters,rename_parameters;rewrite !map_parameters_compose;apply map_parameters_ext;intro x;apply up_rename. Qed.
Lemma up_parameters_subst n P f : subst_parameters (lifts n f) (up_parameters n P)=up_parameters n (subst_parameters f P).
Proof. unfold up_parameters,rename_parameters,subst_parameters;rewrite !map_parameters_compose;apply map_parameters_ext;intro x;apply lifted_up. Qed.
Lemma parameters_inst P t : subst_parameters (replace_zero t) (rename_parameters Datatypes.S P)=P.
Proof. unfold rename_parameters,subst_parameters;rewrite map_parameters_compose;transitivity (map_parameters (fun t=>t) P);[apply map_parameters_ext;intro x;apply instantiate_shift_term|apply map_parameters_identity]. Qed.
Lemma parameters_assign n P a : subst_parameters (assign n a) (up_parameters n P)=P.
Proof. unfold up_parameters,rename_parameters,subst_parameters;rewrite map_parameters_compose;transitivity (map_parameters (fun t=>t) P);[apply map_parameters_ext;intro x;apply assign_up|apply map_parameters_identity]. Qed.
Lemma parameters_shift P f : rename_parameters (lift_rename f) (rename_parameters Datatypes.S P)=rename_parameters Datatypes.S (rename_parameters f P).
Proof. unfold rename_parameters;rewrite !map_parameters_compose;apply map_parameters_ext;intro x;apply rename_shift. Qed.
Lemma parameters_lift P f : subst_parameters (lift_subst f) (rename_parameters Datatypes.S P)=rename_parameters Datatypes.S (subst_parameters f P).
Proof. unfold rename_parameters,subst_parameters;rewrite !map_parameters_compose;apply map_parameters_ext;intro x;apply lift_shift. Qed.
Definition nodes P:=Exp (count_log P).
Definition endpoint P:=Add (context_limit P) (Exp (code_log P)).
Definition contexts P:=Add (context_limit P) (nodes P).
Definition environment_frame P b:=ArithmeticEnvironmentNodesSetup.EnvironmentNodeParameters
 (syntax_bound P) (syntax_table P) (map_bound P) (map_table P)
 (count_bound P) (count_table P) (list_bound P) (list_table P) b.
Definition raw_cost P:=ArithmeticReplacementCodeSetup.cost (environment_frame P (nodes P)) (context_limit P) (context_limit P).
Lemma nodes_rename P f : rename_term f (nodes P)=nodes (rename_parameters f P).
Proof. reflexivity. Qed.
Lemma nodes_subst P f : subst_term f (nodes P)=nodes (subst_parameters f P).
Proof. reflexivity. Qed.
Lemma endpoint_rename P f : rename_term f (endpoint P)=endpoint (rename_parameters f P).
Proof. reflexivity. Qed.
Lemma endpoint_subst P f : subst_term f (endpoint P)=endpoint (subst_parameters f P).
Proof. reflexivity. Qed.
Lemma contexts_rename P f : rename_term f (contexts P)=contexts (rename_parameters f P).
Proof. reflexivity. Qed.
Lemma contexts_subst P f : subst_term f (contexts P)=contexts (subst_parameters f P).
Proof. reflexivity. Qed.
Lemma raw_cost_rename P f : rename_term f (raw_cost P)=raw_cost (rename_parameters f P).
Proof. reflexivity. Qed.
Lemma raw_cost_subst P f : subst_term f (raw_cost P)=raw_cost (subst_parameters f P).
Proof. reflexivity. Qed.
Lemma frame_rename P b f : ArithmeticEnvironmentNodesSetup.rename_parameters f (environment_frame P b)=environment_frame (rename_parameters f P) (rename_term f b).
Proof. reflexivity. Qed.
Lemma frame_subst P b f : ArithmeticEnvironmentNodesSetup.subst_parameters f (environment_frame P b)=environment_frame (subst_parameters f P) (subst_term f b).
Proof. reflexivity. Qed.
Definition conditions P:=And (ArithmeticCertificateMassProgram.model (carrier (mass_resource P)) (mass_table P)) (And (ArithmeticReplacementCodeSetup.models (environment_frame P (nodes P)) (raw_table P) (context_limit P) (context_limit P) (code_log P)) (And (ArithmeticNormalizedFacts.model (normal_bound P) (syntax_table P) (Succ (syntax_bound P)) (normal_table P) (Succ (normal_bound P))) (And (ArithmeticHereditaryFacts.model (source_bound P) (syntax_table P) (Succ (syntax_bound P)) (source_table P) (Succ (source_bound P))) (And (ArithmeticWorkerWorkFacts.model (work_bound P) (source_table P) (Succ (source_bound P)) (work_table P) (Succ (work_bound P))) (And (ArithmeticSubstitutionCodeSetup.models (syntax_bound P) (syntax_table P) (count_bound P) (count_table P) (contexts P) (nodes P) (code_log P)) (And (ArithmeticWeakTargetNodesSyntax.capacity (syntax_bound P) (normal_bound P) (count_bound P) (nodes P)) (And (Le (source_bound P) (map_bound P)) (And (Le (ArithmeticTermNodesBounds.limit (syntax_bound P)) (count_bound P)) (And (Le (ArithmeticUniformRawReplacement.size (Add (Exp (code_log P)) (Add (context_limit P) (context_limit P)))) (map_bound P)) (And (Le (ArithmeticReadbackSupportProjection.head_limit (endpoint P)) (map_bound P)) (And (Le (ArithmeticReadbackRecoveryBounds.destination (endpoint P) (code_limit (mass_resource P))) (syntax_bound P)) (And (Le (ArithmeticReadbackRecoveryBounds.normal (endpoint P) (code_limit (mass_resource P))) (normal_bound P)) (And (Le (ArithmeticRecoveredRawWeak.original_capacity (endpoint P)) (syntax_bound P)) (And (Le (ArithmeticRecoveredRawWeak.normal_capacity (endpoint P) (code_limit (mass_resource P))) (normal_bound P)) (And (Le (ArithmeticReadbackMassQueries.normal_limit (mass_resource P) (endpoint P)) (normal_bound P)) (And (Le (ArithmeticReadbackRawReserve.replacement_rate (raw_cost P) (nodes P)) (rate P)) (And (Le (ArithmeticReadbackRawReserve.replacement_rate (ArithmeticSubstitutionCodeSetup.cost (contexts P) (nodes P)) (nodes P)) (rate P)) (Eq Zero Zero)))))))))))))))))).
Lemma conditions_rename P f : rename_formula f (conditions P)=conditions (rename_parameters f P).
Proof. unfold conditions;cbn [rename_formula];
 rewrite ArithmeticCertificateMassProgram.model_rename,carrier_rename;
 rewrite ArithmeticReplacementCodeSetup.models_rename,frame_rename,nodes_rename;
 rewrite ArithmeticNormalizedFacts.model_rename;
 rewrite ArithmeticHereditaryFacts.model_rename;
 rewrite ArithmeticWorkerWorkFacts.model_rename;
 rewrite ArithmeticSubstitutionCodeSetup.models_rename,contexts_rename,nodes_rename;
 rewrite ArithmeticWeakTargetNodesSyntax.capacity_rename,nodes_rename;
 rewrite ArithmeticTermNodesBounds.limit_rename;
 rewrite ArithmeticUniformRawReplacement.size_rename;
 rewrite ArithmeticReadbackSupportProjection.head_limit_rename,endpoint_rename;
 rewrite ArithmeticReadbackRecoveryBounds.destination_rename,endpoint_rename,code_limit_rename;
 rewrite ArithmeticReadbackRecoveryBounds.normal_rename,endpoint_rename,code_limit_rename;
 rewrite ArithmeticRecoveredRawWeak.original_capacity_rename,endpoint_rename;
 rewrite ArithmeticRecoveredRawWeak.normal_capacity_rename,endpoint_rename,code_limit_rename;
 rewrite ArithmeticReadbackMassQueries.normal_limit_rename,endpoint_rename;
 rewrite ArithmeticReadbackRawReserve.replacement_rate_rename,raw_cost_rename,nodes_rename;
 rewrite ArithmeticReadbackRawReserve.replacement_rate_rename,ArithmeticSubstitutionCodeSetup.cost_rename,contexts_rename,nodes_rename;
 reflexivity. Qed.
Definition mass_model G P (HM:derives G (conditions P)) : derives G (ArithmeticCertificateMassProgram.model (carrier (mass_resource P)) (mass_table P)).
Proof. exact (and_left _ _ _ HM). Defined.
Definition raw_models G P (HM:derives G (conditions P)) : derives G (ArithmeticReplacementCodeSetup.models (environment_frame P (nodes P)) (raw_table P) (context_limit P) (context_limit P) (code_log P)).
Proof. apply and_right in HM;exact (and_left _ _ _ HM). Defined.
Definition normal_model G P (HM:derives G (conditions P)) : derives G (ArithmeticNormalizedFacts.model (normal_bound P) (syntax_table P) (Succ (syntax_bound P)) (normal_table P) (Succ (normal_bound P))).
Proof. apply and_right in HM;apply and_right in HM;exact (and_left _ _ _ HM). Defined.
Definition source_model G P (HM:derives G (conditions P)) : derives G (ArithmeticHereditaryFacts.model (source_bound P) (syntax_table P) (Succ (syntax_bound P)) (source_table P) (Succ (source_bound P))).
Proof. apply and_right in HM;apply and_right in HM;apply and_right in HM;exact (and_left _ _ _ HM). Defined.
Definition work_model G P (HM:derives G (conditions P)) : derives G (ArithmeticWorkerWorkFacts.model (work_bound P) (source_table P) (Succ (source_bound P)) (work_table P) (Succ (work_bound P))).
Proof. apply and_right in HM;apply and_right in HM;apply and_right in HM;apply and_right in HM;exact (and_left _ _ _ HM). Defined.
Definition weak_models G P (HM:derives G (conditions P)) : derives G (ArithmeticSubstitutionCodeSetup.models (syntax_bound P) (syntax_table P) (count_bound P) (count_table P) (contexts P) (nodes P) (code_log P)).
Proof. apply and_right in HM;apply and_right in HM;apply and_right in HM;apply and_right in HM;apply and_right in HM;exact (and_left _ _ _ HM). Defined.
Definition weak_count_capacity G P (HM:derives G (conditions P)) : derives G (ArithmeticWeakTargetNodesSyntax.capacity (syntax_bound P) (normal_bound P) (count_bound P) (nodes P)).
Proof. apply and_right in HM;apply and_right in HM;apply and_right in HM;apply and_right in HM;apply and_right in HM;apply and_right in HM;exact (and_left _ _ _ HM). Defined.
Definition source_capacity G P (HM:derives G (conditions P)) : derives G (Le (source_bound P) (map_bound P)).
Proof. apply and_right in HM;apply and_right in HM;apply and_right in HM;apply and_right in HM;apply and_right in HM;apply and_right in HM;apply and_right in HM;exact (and_left _ _ _ HM). Defined.
Definition count_capacity G P (HM:derives G (conditions P)) : derives G (Le (ArithmeticTermNodesBounds.limit (syntax_bound P)) (count_bound P)).
Proof. apply and_right in HM;apply and_right in HM;apply and_right in HM;apply and_right in HM;apply and_right in HM;apply and_right in HM;apply and_right in HM;apply and_right in HM;exact (and_left _ _ _ HM). Defined.
Definition raw_capacity G P (HM:derives G (conditions P)) : derives G (Le (ArithmeticUniformRawReplacement.size (Add (Exp (code_log P)) (Add (context_limit P) (context_limit P)))) (map_bound P)).
Proof. apply and_right in HM;apply and_right in HM;apply and_right in HM;apply and_right in HM;apply and_right in HM;apply and_right in HM;apply and_right in HM;apply and_right in HM;apply and_right in HM;exact (and_left _ _ _ HM). Defined.
Definition lookup_capacity G P (HM:derives G (conditions P)) : derives G (Le (ArithmeticReadbackSupportProjection.head_limit (endpoint P)) (map_bound P)).
Proof. apply and_right in HM;apply and_right in HM;apply and_right in HM;apply and_right in HM;apply and_right in HM;apply and_right in HM;apply and_right in HM;apply and_right in HM;apply and_right in HM;apply and_right in HM;exact (and_left _ _ _ HM). Defined.
Definition shift_original_capacity G P (HM:derives G (conditions P)) : derives G (Le (ArithmeticReadbackRecoveryBounds.destination (endpoint P) (code_limit (mass_resource P))) (syntax_bound P)).
Proof. apply and_right in HM;apply and_right in HM;apply and_right in HM;apply and_right in HM;apply and_right in HM;apply and_right in HM;apply and_right in HM;apply and_right in HM;apply and_right in HM;apply and_right in HM;apply and_right in HM;exact (and_left _ _ _ HM). Defined.
Definition shift_normal_capacity G P (HM:derives G (conditions P)) : derives G (Le (ArithmeticReadbackRecoveryBounds.normal (endpoint P) (code_limit (mass_resource P))) (normal_bound P)).
Proof. apply and_right in HM;apply and_right in HM;apply and_right in HM;apply and_right in HM;apply and_right in HM;apply and_right in HM;apply and_right in HM;apply and_right in HM;apply and_right in HM;apply and_right in HM;apply and_right in HM;apply and_right in HM;exact (and_left _ _ _ HM). Defined.
Definition weak_original_capacity G P (HM:derives G (conditions P)) : derives G (Le (ArithmeticRecoveredRawWeak.original_capacity (endpoint P)) (syntax_bound P)).
Proof. apply and_right in HM;apply and_right in HM;apply and_right in HM;apply and_right in HM;apply and_right in HM;apply and_right in HM;apply and_right in HM;apply and_right in HM;apply and_right in HM;apply and_right in HM;apply and_right in HM;apply and_right in HM;apply and_right in HM;exact (and_left _ _ _ HM). Defined.
Definition weak_normal_capacity G P (HM:derives G (conditions P)) : derives G (Le (ArithmeticRecoveredRawWeak.normal_capacity (endpoint P) (code_limit (mass_resource P))) (normal_bound P)).
Proof. apply and_right in HM;apply and_right in HM;apply and_right in HM;apply and_right in HM;apply and_right in HM;apply and_right in HM;apply and_right in HM;apply and_right in HM;apply and_right in HM;apply and_right in HM;apply and_right in HM;apply and_right in HM;apply and_right in HM;apply and_right in HM;exact (and_left _ _ _ HM). Defined.
Definition assembly_capacity G P (HM:derives G (conditions P)) : derives G (Le (ArithmeticReadbackMassQueries.normal_limit (mass_resource P) (endpoint P)) (normal_bound P)).
Proof. apply and_right in HM;apply and_right in HM;apply and_right in HM;apply and_right in HM;apply and_right in HM;apply and_right in HM;apply and_right in HM;apply and_right in HM;apply and_right in HM;apply and_right in HM;apply and_right in HM;apply and_right in HM;apply and_right in HM;apply and_right in HM;apply and_right in HM;exact (and_left _ _ _ HM). Defined.
Definition replacement_rate G P (HM:derives G (conditions P)) : derives G (Le (ArithmeticReadbackRawReserve.replacement_rate (raw_cost P) (nodes P)) (rate P)).
Proof. apply and_right in HM;apply and_right in HM;apply and_right in HM;apply and_right in HM;apply and_right in HM;apply and_right in HM;apply and_right in HM;apply and_right in HM;apply and_right in HM;apply and_right in HM;apply and_right in HM;apply and_right in HM;apply and_right in HM;apply and_right in HM;apply and_right in HM;apply and_right in HM;exact (and_left _ _ _ HM). Defined.
Definition weak_rate G P (HM:derives G (conditions P)) : derives G (Le (ArithmeticReadbackRawReserve.replacement_rate (ArithmeticSubstitutionCodeSetup.cost (contexts P) (nodes P)) (nodes P)) (rate P)).
Proof. apply and_right in HM;apply and_right in HM;apply and_right in HM;apply and_right in HM;apply and_right in HM;apply and_right in HM;apply and_right in HM;apply and_right in HM;apply and_right in HM;apply and_right in HM;apply and_right in HM;apply and_right in HM;apply and_right in HM;apply and_right in HM;apply and_right in HM;apply and_right in HM;apply and_right in HM;exact (and_left _ _ _ HM). Defined.
End ArithmeticJointReadbackSetup.
