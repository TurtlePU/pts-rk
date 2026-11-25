(** Fixed models for recovering complete readback. Source and target
    tables are separate; only proved least-model predicates and numerical
    capacities are packaged. Temporary recovery reserves are distinct from
    the raw bounds stored by the joint worker construction. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticCallSyntax ArithmeticCallBounds ArithmeticCallCongruence ArithmeticFactTransport ArithmeticPairDeductions ArithmeticStructuralCallBounds ArithmeticTreeCodes ArithmeticNumeralDeductions ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticHornProofs ArithmeticClauseAssignments ArithmeticClauseInvariant ArithmeticHornInstanceSyntax ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticNormalizedConstruction ArithmeticReadbackShapeSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticShapeModelRecovery ArithmeticSubstitutionModelRecovery
 ArithmeticScopeModelRecovery ArithmeticScopeCarrier ArithmeticStrongInduction.
From PTSrk.SelfConsistency Require Import ArithmeticWeakTargetCodeSetup ArithmeticWeakTargetNodesSyntax
 ArithmeticTermNodesProgram ArithmeticSubstitutionCodeSetup ArithmeticReadbackRawReserve ArithmeticReadbackStepReserve
 ArithmeticRecoveredReadbackStep ArithmeticReadbackScopes ArithmeticReadbackScopeSyntax ArithmeticReadbackFunctionSyntax ArithmeticTermNodesRecovery ArithmeticAdditionCancellation.
From PTSrk.SelfConsistency Require Import ArithmeticWeakTargetModelRecovery ArithmeticDigitBounds.
Module ArithmeticReadbackRecoverySetup.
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
Record parameters:=ReadbackRecoveryParameters {
 source_bound:term;
 source_table:term;
 source_normal_bound:term;
 source_normal:term;
 count_aux_bound:term;
 count_aux:term;
 count_bound:term;
 count_table:term;
 target_bound:term;
 target_table:term;
 target_normal_bound:term;
 target_normal:term;
 context_limit:term;
 count_limit:term;
 code_limit:term;
 certificate_limit:term;
 rate:term
}.
Definition map_parameters (f:term->term) P:=ReadbackRecoveryParameters (f (source_bound P)) (f (source_table P)) (f (source_normal_bound P)) (f (source_normal P)) (f (count_aux_bound P)) (f (count_aux P)) (f (count_bound P)) (f (count_table P)) (f (target_bound P)) (f (target_table P)) (f (target_normal_bound P)) (f (target_normal P)) (f (context_limit P)) (f (count_limit P)) (f (code_limit P)) (f (certificate_limit P)) (f (rate P)).
Lemma map_parameters_ext P f g (H:forall t,f t=g t) : map_parameters f P=map_parameters g P.
Proof. destruct P;unfold map_parameters;cbn [source_bound source_table source_normal_bound source_normal count_aux_bound count_aux count_bound count_table target_bound target_table target_normal_bound target_normal context_limit count_limit code_limit certificate_limit rate];repeat rewrite H;reflexivity. Qed.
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
Definition context_count P:=Add (context_limit P) (Exp (count_limit P)).
Lemma context_count_rename P f : rename_term f (context_count P)=context_count (rename_parameters f P).
Proof. reflexivity. Qed.
Lemma context_count_subst P f : subst_term f (context_count P)=context_count (subst_parameters f P).
Proof. reflexivity. Qed.
Definition raw_limit P:=Add (context_limit P) (Exp (code_limit P)).
Lemma raw_limit_rename P f : rename_term f (raw_limit P)=raw_limit (rename_parameters f P).
Proof. reflexivity. Qed.
Lemma raw_limit_subst P f : subst_term f (raw_limit P)=raw_limit (subst_parameters f P).
Proof. reflexivity. Qed.
Definition conditions P:=(And (ArithmeticWeakTargetCodeSetup.models (source_bound P) (source_table P) (source_normal_bound P) (source_normal P) (count_aux_bound P) (count_aux P) (context_count P) (Exp (count_limit P)) (code_limit P)) (And (ArithmeticTermNodesProgram.model (count_bound P) (count_table P)) (And (ArithmeticWeakTargetNodesSyntax.capacity (source_bound P) (source_normal_bound P) (count_aux_bound P) (Exp (count_limit P))) (And (Le (ArithmeticTermNodesProgram.query (Exp (code_limit P)) (Exp (count_limit P))) (count_bound P)) (And (ArithmeticWeakTargetModelRecovery.models (source_bound P) (source_table P) (source_normal_bound P) (source_normal P) (target_bound P) (target_table P) (target_normal_bound P) (target_normal P) (raw_limit P) (certificate_limit P)) (And (Le (query ReadN [raw_limit P;raw_limit P;(certificate_limit P);raw_limit P]) (target_normal_bound P)) (And (Le (query ReadA [raw_limit P;raw_limit P;(certificate_limit P);raw_limit P]) (target_normal_bound P)) (Le (ArithmeticReadbackRawReserve.replacement_rate (ArithmeticSubstitutionCodeSetup.cost (context_count P) (Exp (count_limit P))) (Exp (count_limit P))) (rate P))))))))).
Lemma conditions_rename P f : rename_formula f (conditions P)=conditions (rename_parameters f P).
Proof.
 unfold conditions;cbn [rename_formula];rewrite ArithmeticWeakTargetCodeSetup.models_rename,
 ArithmeticTermNodesProgram.model_rename,ArithmeticWeakTargetNodesSyntax.capacity_rename,
 ArithmeticTermNodesRecovery.query_rename,ArithmeticWeakTargetModelRecovery.models_rename;
 unfold query;rewrite !invoke_rename;reflexivity.
Qed.
Definition code_models G P (HM:derives G (conditions P)) : derives G (ArithmeticWeakTargetCodeSetup.models (source_bound P) (source_table P) (source_normal_bound P) (source_normal P) (count_aux_bound P) (count_aux P) (context_count P) (Exp (count_limit P)) (code_limit P)).
Proof. exact (and_left _ _ _ HM). Defined.
Definition count_model G P (HM:derives G (conditions P)) : derives G (ArithmeticTermNodesProgram.model (count_bound P) (count_table P)).
Proof. apply and_right in HM;exact (and_left _ _ _ HM). Defined.
Definition large_count_capacity G P (HM:derives G (conditions P)) : derives G (ArithmeticWeakTargetNodesSyntax.capacity (source_bound P) (source_normal_bound P) (count_aux_bound P) (Exp (count_limit P))).
Proof. apply and_right in HM;apply and_right in HM;exact (and_left _ _ _ HM). Defined.
Definition small_count_capacity G P (HM:derives G (conditions P)) : derives G (Le (ArithmeticTermNodesProgram.query (Exp (code_limit P)) (Exp (count_limit P))) (count_bound P)).
Proof. apply and_right in HM;apply and_right in HM;apply and_right in HM;exact (and_left _ _ _ HM). Defined.
Definition weak_models G P (HM:derives G (conditions P)) : derives G (ArithmeticWeakTargetModelRecovery.models (source_bound P) (source_table P) (source_normal_bound P) (source_normal P) (target_bound P) (target_table P) (target_normal_bound P) (target_normal P) (raw_limit P) (certificate_limit P)).
Proof. apply and_right in HM;apply and_right in HM;apply and_right in HM;apply and_right in HM;exact (and_left _ _ _ HM). Defined.
Definition normal_capacity G P (HM:derives G (conditions P)) : derives G (Le (query ReadN [raw_limit P;raw_limit P;(certificate_limit P);raw_limit P]) (target_normal_bound P)).
Proof. apply and_right in HM;apply and_right in HM;apply and_right in HM;apply and_right in HM;apply and_right in HM;exact (and_left _ _ _ HM). Defined.
Definition atomic_capacity G P (HM:derives G (conditions P)) : derives G (Le (query ReadA [raw_limit P;raw_limit P;(certificate_limit P);raw_limit P]) (target_normal_bound P)).
Proof. apply and_right in HM;apply and_right in HM;apply and_right in HM;apply and_right in HM;apply and_right in HM;apply and_right in HM;exact (and_left _ _ _ HM). Defined.
Definition rate_capacity G P (HM:derives G (conditions P)) : derives G (Le (ArithmeticReadbackRawReserve.replacement_rate (ArithmeticSubstitutionCodeSetup.cost (context_count P) (Exp (count_limit P))) (Exp (count_limit P))) (rate P)).
Proof. apply and_right in HM;apply and_right in HM;apply and_right in HM;apply and_right in HM;apply and_right in HM;apply and_right in HM;apply and_right in HM;exact HM. Defined.
Definition source_model G P (HM:derives G (conditions P)) : derives G (model (source_bound P) (source_table P) (Succ (source_bound P))).
Proof. exact (ArithmeticWeakTargetModelRecovery.original G (source_bound P) (source_table P) (source_normal_bound P) (source_normal P) (target_bound P) (target_table P) (target_normal_bound P) (target_normal P) (raw_limit P) (certificate_limit P) (weak_models G P HM)). Defined.
Definition source_normal_model G P (HM:derives G (conditions P)) : derives G (ArithmeticNormalizedFacts.model (source_normal_bound P) (source_table P) (Succ (source_bound P)) (source_normal P) (Succ (source_normal_bound P))).
Proof. exact (ArithmeticWeakTargetModelRecovery.normalized G (source_bound P) (source_table P) (source_normal_bound P) (source_normal P) (target_bound P) (target_table P) (target_normal_bound P) (target_normal P) (raw_limit P) (certificate_limit P) (weak_models G P HM)). Defined.
Definition target_model G P (HM:derives G (conditions P)) : derives G (model (target_bound P) (target_table P) (Succ (target_bound P))).
Proof. exact (ArithmeticWeakTargetModelRecovery.target_original G (source_bound P) (source_table P) (source_normal_bound P) (source_normal P) (target_bound P) (target_table P) (target_normal_bound P) (target_normal P) (raw_limit P) (certificate_limit P) (weak_models G P HM)). Defined.
Definition target_normal_model G P (HM:derives G (conditions P)) : derives G (ArithmeticNormalizedFacts.model (target_normal_bound P) (target_table P) (Succ (target_bound P)) (target_normal P) (Succ (target_normal_bound P))).
Proof. exact (ArithmeticWeakTargetModelRecovery.target_normalized G (source_bound P) (source_table P) (source_normal_bound P) (source_normal P) (target_bound P) (target_table P) (target_normal_bound P) (target_normal P) (raw_limit P) (certificate_limit P) (weak_models G P HM)). Defined.
Definition source_scope_head G P n t (HM:derives G (conditions P))
 (HN:derives G (Le n (context_limit P))) (HT:derives G (Le t (Exp (code_limit P)))) : derives G (Le (invoke Scope [n;t]) (source_bound P)).
Proof.
 eapply transitive;[|exact (ArithmeticSubstitutionCodeSetup.scope_capacity G (source_bound P) (source_table P) (count_aux_bound P) (count_aux P) (context_count P) (Exp (count_limit P)) (code_limit P)
 (ArithmeticWeakTargetCodeSetup.raw_models G (source_bound P) (source_table P) (source_normal_bound P) (source_normal P) (count_aux_bound P) (count_aux P) (context_count P) (Exp (count_limit P)) (code_limit P) (code_models G P HM)))].
 apply ArithmeticStructuralCallBounds.pair_monotone;[apply reflexive|].
 apply ArithmeticStructuralCallBounds.pair_monotone.
 - eapply transitive;[exact HN|apply ArithmeticAdditionCancellation.extend_right].
 - apply ArithmeticStructuralCallBounds.pair_monotone;[exact HT|apply reflexive].
Defined.
Definition recover_weak G P n t d u (HM:derives G (conditions P))
 (HF:derives G (ArithmeticWeakTargetModelRecovery.weak (source_normal_bound P) (source_normal P) n t d u))
 (HN:derives G (Le n (context_limit P))) (HT:derives G (Le t (Exp (code_limit P))))
 (HD:derives G (Le d (certificate_limit P))) (HU:derives G (Le u (Exp (code_limit P)))) :
 derives G (ArithmeticWeakTargetModelRecovery.weak (target_normal_bound P) (target_normal P) n t d u).
Proof.
 eapply ArithmeticWeakTargetModelRecovery.recover;[exact (weak_models G P HM)|exact HF|].
 apply and_intro;[eapply transitive;[exact HN|apply ArithmeticAdditionCancellation.extend_right]|].
 apply and_intro;[eapply transitive;[exact HT|apply ArithmeticDigitBounds.extend_left]|].
 apply and_intro;[exact HD|eapply transitive;[exact HU|apply ArithmeticDigitBounds.extend_left]].
Defined.
Definition target_head G normal P n t d u (HM:derives G (conditions P))
 (HN:derives G (Le n (context_limit P))) (HT:derives G (Le t (Exp (code_limit P))))
 (HD:derives G (Le d (certificate_limit P))) (HU:derives G (Le u (Exp (code_limit P)))) :
 derives G (Le (query (ArithmeticReadbackFunctionSyntax.op normal) [n;t;d;u]) (target_normal_bound P)).
Proof.
 eapply transitive with (t:=query (ArithmeticReadbackFunctionSyntax.op normal) [raw_limit P;raw_limit P;(certificate_limit P);raw_limit P]).
 - apply ArithmeticStructuralCallBounds.pair_monotone;[apply reflexive|].
   apply ArithmeticStructuralCallBounds.pair_monotone;[eapply transitive;[exact HN|apply ArithmeticAdditionCancellation.extend_right]|].
   apply ArithmeticStructuralCallBounds.pair_monotone;[eapply transitive;[exact HT|apply ArithmeticDigitBounds.extend_left]|].
   apply ArithmeticStructuralCallBounds.pair_monotone;[exact HD|].
   apply ArithmeticStructuralCallBounds.pair_monotone;[eapply transitive;[exact HU|apply ArithmeticDigitBounds.extend_left]|apply reflexive].
 - destruct normal;[exact (normal_capacity G P HM)|exact (atomic_capacity G P HM)].
Defined.
Definition scope_endpoint G P q out n t d v (HM:derives G (conditions P))
 (HF:derives G (ArithmeticNormalizedFacts.fact (source_normal P) (Succ (source_normal_bound P))
   (ArithmeticReadbackScopeSyntax.operation q) [n;t;d;v]))
 (HN:derives G (Le n (context_limit P)))
 (HV:derives G (Le (ArithmeticReadbackScopeSyntax.endpoint out t v) (Exp (code_limit P)))) :
 derives G (ArithmeticCheckerFacts.fact (source_table P) (Succ (source_bound P)) Scope
 [n;ArithmeticReadbackScopeSyntax.endpoint out t v]).
Proof.
 eapply ArithmeticReadbackScopes.endpoint_scope;
 [apply reflexive|exact (source_model G P HM)|exact (source_model G P HM)|exact (source_normal_model G P HM)|exact HF|].
 eapply source_scope_head;[exact HM|exact HN|exact HV].
Defined.
End ArithmeticReadbackRecoverySetup.
Print Assumptions ArithmeticReadbackRecoverySetup.recover_weak.
Print Assumptions ArithmeticReadbackRecoverySetup.target_head.
