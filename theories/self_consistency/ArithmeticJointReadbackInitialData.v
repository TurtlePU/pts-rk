(** Construct the initial count and mass witnesses from actual input facts.
    Scoped environments reuse the existing length-forgetting initializer. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import
 ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDomainDeductions
 ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticExponentLaws
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram
 ArithmeticNormalizedFacts ArithmeticHereditaryFacts ArithmeticTermNodesProgram
 ArithmeticEnvironmentNodesProgram ArithmeticEnvironmentInvariantProgram
 ArithmeticEnvironmentNodesSetup ArithmeticInitialEnvironmentNodesSyntax
 ArithmeticScopedEnvironmentListSyntax ArithmeticScopedEnvironmentList
 ArithmeticScopedNodeWitness ArithmeticReplacementCodeSetup ArithmeticSubstitutionCodeSetup
 ArithmeticShiftNodesSyntax ArithmeticCertificateMassProgram ArithmeticReadbackMassCarrier
 ArithmeticReadbackSupportAssembly ArithmeticReadbackFunctionSyntax ArithmeticReadbackScopes
 ArithmeticReadbackScopeSyntax ArithmeticJointReadbackSetup ArithmeticJointReadbackData
 ArithmeticJointReadbackResources ArithmeticJointReadbackUpdates.
Module ArithmeticJointReadbackInitialData.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticJointReadbackSetup.ArithmeticJointReadbackSetup
 ArithmeticJointReadbackData.ArithmeticJointReadbackData
 ArithmeticJointReadbackResources.ArithmeticJointReadbackResources.

Definition node_model G P (HM:derives G (conditions P)) :
 derives G (ArithmeticTermNodesProgram.model (count_bound P) (count_table P)).
Proof. exact (ArithmeticSubstitutionCodeSetup.node_model G _ _ _ _ _ _ _ (weak_models G P HM)). Defined.
Definition list_model G P (HM:derives G (conditions P)) :
 derives G (ArithmeticEnvironmentNodesProgram.model (list_bound P) (count_bound P) (count_table P) (list_table P)).
Proof. exact (ArithmeticEnvironmentNodesSetup.list_model G _
 (ArithmeticReplacementCodeSetup.worker_models G _ _ _ _ _ (raw_models G P HM))). Defined.
Definition count G P a n t (HM:derives G (conditions P))
 (HS:derives G (scope P n t)) (HB:derives G (Le t (Exp a))) :
 derives G (counted P a t).
Proof. eapply ArithmeticScopedNodeWitness.bounded;
 [exact (original_model G P HM)|exact (node_model G P HM)|exact (count_capacity G P HM)|exact HS|exact HB]. Defined.

Definition list_capacity G P a (HM:derives G (conditions P))
 (HA:derives G (Le a (count_log P))) :
 derives G (Le (ArithmeticEnvironmentNodesProgram.query (Exp a) (map_bound P)) (list_bound P)).
Proof.
 eapply transitive;[|exact (ArithmeticEnvironmentNodesSetup.list_capacity G _
 (ArithmeticReplacementCodeSetup.worker_models G _ _ _ _ _ (raw_models G P HM)))].
 apply ArithmeticShiftNodesSyntax.query_monotone;[apply ArithmeticExponentLaws.monotone;exact HA|apply reflexive].
Defined.
Definition list_with_model G P I a n k E (HM:derives G (conditions P))
 (MI:derives G (ArithmeticEnvironmentInvariantProgram.model Scope (map_bound P)
   (syntax_table P) (Succ (syntax_bound P)) I (Succ (map_bound P))))
 (HA:derives G (Le a (count_log P))) (HS:derives G (scoped P n k E))
 (HB:derives G (Le E (Exp a))) : derives G (listed P a E).
Proof.
 eapply (ArithmeticScopedEnvironmentList.initialize G (environment_frame P (Exp a)) I E n k).
 - apply and_intro;[exact (environment_model G P HM)|exact MI].
 - apply and_intro;[exact (original_model G P HM)|].
   apply and_intro;[exact (node_model G P HM)|].
   apply and_intro;[exact MI|].
   apply and_intro;[exact (list_model G P HM)|].
   apply and_intro;[exact (count_capacity G P HM)|exact (list_capacity G P a HM HA)].
 - exact HS.
 - exact HB.
Defined.
Definition list G P a n k E (HM:derives G (conditions P))
 (HA:derives G (Le a (count_log P))) (HS:derives G (scoped P n k E))
 (HB:derives G (Le E (Exp a))) : derives G (listed P a E).
Proof.
 pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite conditions_rename in PM.
 pose proof (renaming _ _ Datatypes.S HA) as PA;cbn [rename_formula rename_term] in PA.
 pose proof (renaming _ _ Datatypes.S HS) as PS;rewrite scoped_rename in PS.
 pose proof (renaming _ _ Datatypes.S HB) as PB;cbn [rename_formula rename_term] in PB.
 eapply ex_elim;[exact (ArithmeticEnvironmentInvariantProgram.exists_model G Scope
 (map_bound P) (syntax_table P) (Succ (syntax_bound P)) (Succ (map_bound P)))|].
 unfold shift_formula;rewrite listed_rename.
 eapply list_with_model;[relax PM|eapply and_right;apply here|relax PA|relax PS|relax PB].
Defined.
Definition opaque G P op n t c v (HM:derives G (conditions P))
 (HB:derives G (Le (Succ c) (ArithmeticReadbackMassCarrier.mass_limit (mass_resource P))))
 (HR:derives G (ArithmeticNormalizedFacts.fact (normal_table P) (Succ (normal_bound P)) op [n;t;c;v])) :
 derives G (read P op n t c v (Succ c)).
Proof. apply and_intro;[exact (ArithmeticReadbackMassCarrier.opaque G _ _ c (mass_model G P HM) HB)|exact HR]. Defined.
Definition input_scope G P normal n t c v (HM:derives G (conditions P))
 (HR:derives G (ArithmeticNormalizedFacts.fact (normal_table P) (Succ (normal_bound P))
   (ArithmeticReadbackFunctionSyntax.op normal) [n;t;c;v]))
 (BN:derives G (Le n (context_limit P))) (BT:derives G (Le t (Exp (code_log P)))) :
 derives G (scope P n t).
Proof.
 refine (ArithmeticReadbackScopes.endpoint_scope G
   (if normal then ArithmeticReadbackScopeSyntax.NormalRead else ArithmeticReadbackScopeSyntax.AtomicRead) false
   (normal_bound P) (syntax_bound P) (syntax_bound P) (syntax_table P) (normal_table P) (syntax_table P) n t c v
   _ (original_model G P HM) (original_model G P HM) (normal_model G P HM) _ _).
 - apply reflexive.
 - destruct normal;exact HR.
 - exact (ArithmeticJointReadbackUpdates.scope_head G P n t HM BN BT).
Defined.
End ArithmeticJointReadbackInitialData.
Print Assumptions ArithmeticJointReadbackInitialData.list.
Print Assumptions ArithmeticJointReadbackInitialData.input_scope.
