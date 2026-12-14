(** Numerical seeds for single substitution are chosen before the worker.
    The existing 53-table lift package is reused unchanged with a larger seed. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionCancellation ArithmeticDigitBounds
 ArithmeticFormulaActions ArithmeticCheckerFacts ArithmeticNormalizedFacts ArithmeticHereditaryNormalSetup
 ArithmeticVariableEnvironmentProgram ArithmeticIdentityReplaceSetup ArithmeticIdentityReplacementModels ArithmeticVariableListBounds
 ArithmeticScopeCarrier ArithmeticNormalCallBounds ArithmeticSingleEnvironmentBounds ArithmeticContextLookupModelSyntax
 ArithmeticTypingShiftSetup ArithmeticTypingShiftModelLimits ArithmeticTypedModelSyntax
 ArithmeticTypedLiftSetup ArithmeticTypedLiftModelLimits ArithmeticTypedLiftModelActions ArithmeticTypedSingleSetup.
Module ArithmeticTypedSingleModelLimits.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticAdditionCancellation.ArithmeticAdditionCancellation
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Definition lookup_limit P:=ArithmeticContextLookupModelSyntax.completion_limit
 (ArithmeticTypingShiftModelLimits.context_limit (ArithmeticTypedLiftModelLimits.source_seed P)).
Definition normal_limit P:=Add (ArithmeticHereditaryNormalSetup.normal_bound P)
 (ArithmeticNormalCallBounds.both_head (Add (ArithmeticHereditaryNormalSetup.normal_bound P) (lookup_limit P))
 (Add (ArithmeticHereditaryNormalSetup.normal_bound P) (lookup_limit P))).
Definition syntax_limit P:=Add (lookup_limit P)
 (Add (ArithmeticScopeCarrier.scope_limit (Add (ArithmeticHereditaryNormalSetup.normal_bound P) (lookup_limit P)))
 (ArithmeticVariableListBounds.limit (normal_limit P))).
Definition worker_limit P:=ArithmeticVariableListBounds.limit (syntax_limit P).
Definition entry_limit P:=ArithmeticIdentityReplacementModels.aux_bound (syntax_limit P) (worker_limit P).
Definition template P:=ArithmeticHereditaryNormalSetup.HereditaryNormalParameters
 (syntax_limit P) (normal_limit P) (Add (worker_limit P) (ArithmeticSingleEnvironmentBounds.limit (syntax_limit P)))
 (entry_limit P) Zero Zero Zero Zero.
Definition identity_instance P R N T U A:=ArithmeticIdentityReplaceSetup.IdentityReplaceParameters
 (syntax_limit P) (normal_limit P) (worker_limit P) (entry_limit P) R N T U A.
Definition instance P R N IR IN IT IU IA a:=ArithmeticTypedSingleSetup.TypedSingleParameters
 (ArithmeticTypedLiftModelLimits.instance P (template P) a) (identity_instance P IR IN IT IU IA) R N.
Lemma lookup_limit_rename P f : rename_term f (lookup_limit P)=lookup_limit (ArithmeticHereditaryNormalSetup.rename_parameters f P).
Proof. unfold lookup_limit;rewrite ArithmeticContextLookupModelSyntax.completion_limit_rename,ArithmeticTypingShiftModelLimits.context_limit_rename,ArithmeticTypedLiftModelActions.source_seed_rename;reflexivity. Qed.
Lemma normal_limit_rename P f : rename_term f (normal_limit P)=normal_limit (ArithmeticHereditaryNormalSetup.rename_parameters f P).
Proof. unfold normal_limit;cbn [rename_term];rewrite ArithmeticNormalCallBounds.both_rename;cbn [rename_term];rewrite !lookup_limit_rename;reflexivity. Qed.
Lemma syntax_limit_rename P f : rename_term f (syntax_limit P)=syntax_limit (ArithmeticHereditaryNormalSetup.rename_parameters f P).
Proof. unfold syntax_limit;cbn [rename_term];rewrite ArithmeticScopeCarrier.scope_limit_rename,ArithmeticVariableListBounds.limit_rename;cbn [rename_term];rewrite !lookup_limit_rename,normal_limit_rename;reflexivity. Qed.
Lemma worker_limit_rename P f : rename_term f (worker_limit P)=worker_limit (ArithmeticHereditaryNormalSetup.rename_parameters f P).
Proof. unfold worker_limit;rewrite ArithmeticVariableListBounds.limit_rename,syntax_limit_rename;reflexivity. Qed.
Lemma entry_limit_rename P f : rename_term f (entry_limit P)=entry_limit (ArithmeticHereditaryNormalSetup.rename_parameters f P).
Proof. unfold entry_limit,ArithmeticIdentityReplacementModels.aux_bound;rewrite ArithmeticVariableEnvironmentProgram.query_rename;cbn [rename_term];rewrite syntax_limit_rename,worker_limit_rename;reflexivity. Qed.
Lemma template_rename P f : ArithmeticHereditaryNormalSetup.rename_parameters f (template P)=
 template (ArithmeticHereditaryNormalSetup.rename_parameters f P).
Proof. unfold template,ArithmeticHereditaryNormalSetup.rename_parameters,ArithmeticHereditaryNormalSetup.map_parameters;
 cbn [ArithmeticHereditaryNormalSetup.syntax_bound ArithmeticHereditaryNormalSetup.normal_bound
 ArithmeticHereditaryNormalSetup.worker_bound ArithmeticHereditaryNormalSetup.entry_bound
 ArithmeticHereditaryNormalSetup.syntax_table ArithmeticHereditaryNormalSetup.normal_table
 ArithmeticHereditaryNormalSetup.worker_table ArithmeticHereditaryNormalSetup.entry_table rename_term];
 rewrite syntax_limit_rename,normal_limit_rename,worker_limit_rename,entry_limit_rename,
 ArithmeticSingleEnvironmentBounds.limit_rename,syntax_limit_rename;reflexivity. Qed.
Lemma identity_instance_rename P R N T U A f : ArithmeticIdentityReplaceSetup.rename_parameters f (identity_instance P R N T U A)=
 identity_instance (ArithmeticHereditaryNormalSetup.rename_parameters f P) (rename_term f R) (rename_term f N)
 (rename_term f T) (rename_term f U) (rename_term f A).
Proof. unfold identity_instance,ArithmeticIdentityReplaceSetup.rename_parameters,ArithmeticIdentityReplaceSetup.map_parameters;
 cbn [ArithmeticIdentityReplaceSetup.syntax_bound ArithmeticIdentityReplaceSetup.normal_bound
 ArithmeticIdentityReplaceSetup.worker_bound ArithmeticIdentityReplaceSetup.entry_bound
 ArithmeticIdentityReplaceSetup.syntax_table ArithmeticIdentityReplaceSetup.normal_table ArithmeticIdentityReplaceSetup.source_table
 ArithmeticIdentityReplaceSetup.worker_table ArithmeticIdentityReplaceSetup.entry_table];
 rewrite syntax_limit_rename,normal_limit_rename,worker_limit_rename,entry_limit_rename;reflexivity. Qed.
Lemma lookup_limit_subst P f : subst_term f (lookup_limit P)=lookup_limit (ArithmeticHereditaryNormalSetup.subst_parameters f P).
Proof. unfold lookup_limit;rewrite ArithmeticContextLookupModelSyntax.completion_limit_subst,ArithmeticTypingShiftModelLimits.context_limit_subst,ArithmeticTypedLiftModelActions.source_seed_subst;reflexivity. Qed.
Lemma normal_limit_subst P f : subst_term f (normal_limit P)=normal_limit (ArithmeticHereditaryNormalSetup.subst_parameters f P).
Proof. unfold normal_limit;cbn [subst_term];rewrite ArithmeticNormalCallBounds.both_subst;cbn [subst_term];rewrite !lookup_limit_subst;reflexivity. Qed.
Lemma syntax_limit_subst P f : subst_term f (syntax_limit P)=syntax_limit (ArithmeticHereditaryNormalSetup.subst_parameters f P).
Proof. unfold syntax_limit;cbn [subst_term];rewrite ArithmeticScopeCarrier.scope_limit_subst,ArithmeticVariableListBounds.limit_subst;cbn [subst_term];rewrite !lookup_limit_subst,normal_limit_subst;reflexivity. Qed.
Lemma worker_limit_subst P f : subst_term f (worker_limit P)=worker_limit (ArithmeticHereditaryNormalSetup.subst_parameters f P).
Proof. unfold worker_limit;rewrite ArithmeticVariableListBounds.limit_subst,syntax_limit_subst;reflexivity. Qed.
Lemma entry_limit_subst P f : subst_term f (entry_limit P)=entry_limit (ArithmeticHereditaryNormalSetup.subst_parameters f P).
Proof. unfold entry_limit,ArithmeticIdentityReplacementModels.aux_bound;rewrite ArithmeticVariableEnvironmentProgram.query_subst;cbn [subst_term];rewrite syntax_limit_subst,worker_limit_subst;reflexivity. Qed.
Lemma template_subst P f : ArithmeticHereditaryNormalSetup.subst_parameters f (template P)=
 template (ArithmeticHereditaryNormalSetup.subst_parameters f P).
Proof. unfold template,ArithmeticHereditaryNormalSetup.subst_parameters,ArithmeticHereditaryNormalSetup.map_parameters;
 cbn [ArithmeticHereditaryNormalSetup.syntax_bound ArithmeticHereditaryNormalSetup.normal_bound
 ArithmeticHereditaryNormalSetup.worker_bound ArithmeticHereditaryNormalSetup.entry_bound
 ArithmeticHereditaryNormalSetup.syntax_table ArithmeticHereditaryNormalSetup.normal_table
 ArithmeticHereditaryNormalSetup.worker_table ArithmeticHereditaryNormalSetup.entry_table subst_term];
 rewrite syntax_limit_subst,normal_limit_subst,worker_limit_subst,entry_limit_subst,
 ArithmeticSingleEnvironmentBounds.limit_subst,syntax_limit_subst;reflexivity. Qed.
Lemma identity_instance_subst P R N T U A f : ArithmeticIdentityReplaceSetup.subst_parameters f (identity_instance P R N T U A)=
 identity_instance (ArithmeticHereditaryNormalSetup.subst_parameters f P) (subst_term f R) (subst_term f N)
 (subst_term f T) (subst_term f U) (subst_term f A).
Proof. unfold identity_instance,ArithmeticIdentityReplaceSetup.subst_parameters,ArithmeticIdentityReplaceSetup.map_parameters;
 cbn [ArithmeticIdentityReplaceSetup.syntax_bound ArithmeticIdentityReplaceSetup.normal_bound
 ArithmeticIdentityReplaceSetup.worker_bound ArithmeticIdentityReplaceSetup.entry_bound
 ArithmeticIdentityReplaceSetup.syntax_table ArithmeticIdentityReplaceSetup.normal_table ArithmeticIdentityReplaceSetup.source_table
 ArithmeticIdentityReplaceSetup.worker_table ArithmeticIdentityReplaceSetup.entry_table];
 rewrite syntax_limit_subst,normal_limit_subst,worker_limit_subst,entry_limit_subst;reflexivity. Qed.
Definition identity_capacity G P : derives G
 (Le (ArithmeticVariableListBounds.limit (normal_limit P)) (syntax_limit P)).
Proof. unfold syntax_limit;ArithmeticTypedLiftModelLimits.sum_cover. Defined.
Definition ready G P R N IR IN IT IU IA a
 (MH:derives G (ArithmeticTypedLiftSetup.conditions (ArithmeticTypedLiftModelLimits.instance P (template P) a)))
 (MI:derives G (ArithmeticIdentityReplaceSetup.conditions (identity_instance P IR IN IT IU IA)))
 (MR:derives G (model (lookup_limit P) R (Succ (lookup_limit P))))
 (MN:derives G (ArithmeticNormalizedFacts.model (ArithmeticHereditaryNormalSetup.normal_bound P) R
 (Succ (lookup_limit P)) N (Succ (ArithmeticHereditaryNormalSetup.normal_bound P)))) :
 derives G (ArithmeticTypedSingleSetup.conditions (instance P R N IR IN IT IU IA a)).
Proof.
 unfold ArithmeticTypedSingleSetup.conditions.
 apply and_intro;[exact MH|].
 apply and_intro;[exact MI|].
 apply and_intro;[exact MR|].
 apply and_intro;[exact MN|].
 apply and_intro.
 - change (derives G (Le (lookup_limit P) (syntax_limit P)));unfold syntax_limit;apply extend_right.
 - apply and_intro.
   + change (derives G (Le (ArithmeticScopeCarrier.scope_limit (Add (ArithmeticHereditaryNormalSetup.normal_bound P) (lookup_limit P))) (syntax_limit P))).
     unfold syntax_limit;ArithmeticTypedLiftModelLimits.sum_cover.
   + apply and_intro.
     * change (derives G (Le (ArithmeticNormalCallBounds.both_head (Add (ArithmeticHereditaryNormalSetup.normal_bound P) (lookup_limit P)) (Add (ArithmeticHereditaryNormalSetup.normal_bound P) (lookup_limit P))) (normal_limit P))).
       unfold normal_limit;apply ArithmeticDigitBounds.extend_left.
     * apply and_intro;[change (derives G (Le (ArithmeticHereditaryNormalSetup.normal_bound P) (normal_limit P)));unfold normal_limit;apply extend_right|].
       apply and_intro;[exact (ArithmeticTypedLiftModelLimits.enlarged_syntax G P (template P) a)|].
       apply and_intro.
       -- eapply transitive;[apply extend_right|exact (ArithmeticTypedLiftModelLimits.enlarged_worker G P (template P) a)].
       -- apply and_intro.
          ++ eapply transitive;[apply ArithmeticDigitBounds.extend_left|exact (ArithmeticTypedLiftModelLimits.enlarged_worker G P (template P) a)].
          ++ apply and_intro;[exact (ArithmeticTypedLiftModelLimits.enlarged_normal G P (template P) a)|].
             apply and_intro;[|apply eq_reflexivity].
             eapply transitive;[apply ArithmeticTypedModelSyntax.syntax_cover|
              exact (ArithmeticTypedLiftSetup.target_syntax_cover G _ MH)].
Defined.
End ArithmeticTypedSingleModelLimits.
Print Assumptions ArithmeticTypedSingleModelLimits.ready.
