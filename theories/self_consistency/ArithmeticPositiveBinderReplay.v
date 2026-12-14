(** For an arbitrary hereditary rank, compute the ordinary simultaneous
    replacement inside the smaller model.  If it is normal in the terminal
    observer, it gives the very same hereditary output in the smaller table.
    The graph and its bounded result are constructed here. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions
 ArithmeticPrefixRules ArithmeticLocalAssignments ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticTreeCodes ArithmeticFactTransport ArithmeticCallSyntax ArithmeticCallBounds
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax
 ArithmeticUniformRawReplacement ArithmeticUniformRawTransfer ArithmeticFusedZeroReentry
 ArithmeticFusedZeroReplaySyntax ArithmeticFusedZeroReplay ArithmeticRawReplacementProgram
 ArithmeticRawNormalRecovery ArithmeticStructuralCallBounds ArithmeticJointApplicationBounds
 ArithmeticWorkerBodySiblingOrigin ArithmeticHereditaryProgram ArithmeticHereditaryCarrier ArithmeticHereditaryFunctionality ArithmeticSourceModelWitnesses
 ArithmeticSourcePremiseInduction ArithmeticSourceStageSelection ArithmeticDomainSyntax
 ArithmeticDigitBounds ArithmeticDiscreteOrder.
Module ArithmeticPositiveBinderReplay.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticHereditaryNormalSyntax.ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax
 ArithmeticSourcePremiseInduction.ArithmeticSourcePremiseInduction.

(** The seven fields are input bound, target and source scopes, environment,
    source term, terminal result, and hereditary rank. *)
Definition request S N (p:nat->term):=And (conditions S) (And (conditions N)
 (And (ArithmeticUniformRawReplacement.inputs (syntax_bound S) (syntax_table S) (worker_bound S) (worker_table S) (p 0) (p 1) (p 2) (p 3) (p 4))
 (And (ArithmeticFusedZeroReentry.reserve N (p 0)) (And (Le (syntax_bound N) (syntax_bound S)) (And (Le (worker_bound N) (worker_bound S))
 (And (Le (p 6) (ArithmeticUniformRawReplacement.size (p 0))) (ArithmeticTypedEnvironmentSyntax.replaced S (p 6) (p 1) (p 3) (p 4) (p 5)))))))).
Definition ordinary N (p:nat->term) T u:=And (ArithmeticFusedZeroReplaySyntax.raw_model N (ArithmeticUniformRawReplacement.size (p 0)) T) (And (Le u (ArithmeticUniformRawReplacement.size (p 0)))
 (And (ArithmeticFusedZeroReplaySyntax.raw (ArithmeticUniformRawReplacement.size (p 0)) T (p 1) (p 3) (p 4) u) (fact (syntax_table N) (Succ (syntax_bound N)) Scope [p 1;u]))).
Definition success N (p:nat->term) u:=And (Eq u (p 5)) (ArithmeticTypedEnvironmentSyntax.replaced N (p 6) (p 1) (p 3) (p 4) (p 5)).
Lemma request_rename S N p f:rename_formula f (request S N p)=request (rename_parameters f S) (rename_parameters f N) (acted f p).
Proof. unfold request;cbn [rename_formula];rewrite !conditions_rename,ArithmeticUniformRawReplacement.inputs_rename,ArithmeticFusedZeroReentry.reserve_rename,ArithmeticUniformRawReplacement.size_rename,ArithmeticTypedEnvironmentSyntax.replaced_rename;reflexivity. Qed.
Lemma ordinary_rename N p T u f:rename_formula f (ordinary N p T u)=ordinary (rename_parameters f N) (acted f p) (rename_term f T) (rename_term f u).
Proof. unfold ordinary,ArithmeticFusedZeroReplaySyntax.raw_model,ArithmeticFusedZeroReplaySyntax.raw;cbn [rename_formula];rewrite ArithmeticRawReplacementProgram.model_rename,
 ArithmeticRawReplacementProgram.fact_rename,fact_rename;cbn [rename_term];rewrite !ArithmeticUniformRawReplacement.size_rename;reflexivity. Qed.
Lemma success_rename N p u f:rename_formula f (success N p u)=success (rename_parameters f N) (acted f p) (rename_term f u).
Proof. unfold success;cbn [rename_formula];rewrite ArithmeticTypedEnvironmentSyntax.replaced_rename;reflexivity. Qed.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let K:=constr:(and_right _ _ _ H) in get K].
Definition replay G S N p T u (H:derives G (request S N p)) (R:derives G (ordinary N p T u))
 (NU:derives G (normal S (p 1) u)):derives G (success N p u).
Proof.
 assert (MS:derives G (conditions S)) by (get H);assert (MN:derives G (conditions N)) by (get H).
 assert (C:derives G (ArithmeticFusedZeroReentry.reserve N (p 0))) by (get H).
 assert (D:derives G (ArithmeticUniformRawReplacement.inputs (syntax_bound S) (syntax_table S) (worker_bound S) (worker_table S) (p 0) (p 1) (p 2) (p 3) (p 4))) by (get H).
 assert (NV:derives G (normal N (p 1) u)).
 { eapply (ArithmeticRawNormalRecovery.recover _ true);[exact (normal_model _ _ MS)|exact (original_model _ _ MN)|exact (normal_model _ _ MN)|
 do 2 eapply and_right;exact C|exact NU|get R|].
 apply ArithmeticStructuralCallBounds.pair_monotone;[apply reflexive|];apply ArithmeticStructuralCallBounds.pair_monotone;[get D|];
 apply ArithmeticStructuralCallBounds.pair_monotone;[get R|apply reflexive]. }
 assert (RV:derives G (ArithmeticTypedEnvironmentSyntax.replaced N (p 6) (p 1) (p 3) (p 4) u)).
 { eapply (ArithmeticFusedZeroReplay.Ranked.replay (p 6) _ N (ArithmeticUniformRawReplacement.size (p 0)) T);[get H|exact MN|get R|get C|get R|exact NV]. }
 assert (EQ:derives G (Eq u (p 5))).
 { eapply (ArithmeticHereditaryFunctionality.replace_unique G (ArithmeticWorkerBodySiblingOrigin.frame S));[exact (ArithmeticWorkerBodySiblingOrigin.functional _ _ MS)|eapply (ArithmeticHereditaryCarrier.two_model_fact _ _ _ _ _ _ _ _ _ ArithmeticHereditaryProgram.Replace);
  [get H|get H|exact (original_model _ _ MN)|exact (original_model _ _ MS)|exact (worker_model _ _ MN)|exact (worker_model _ _ MS)|exact RV]|get H]. }
 apply and_intro;[exact EQ|eapply ArithmeticFactTransport.transport;[|exact RV];do 4 (split;[apply eq_reflexivity|]);split;[exact EQ|exact tt]].
Defined.
Definition with_table G S N p T B (H:derives G (request S N p)) (MT:derives G (ArithmeticFusedZeroReplaySyntax.raw_model N (ArithmeticUniformRawReplacement.size (p 0)) T))
 (C:forall J f u,ArithmeticSourceModelWitnesses.extends G J f->derives J (ordinary (rename_parameters f N) (acted f p) (rename_term f T) u)->derives J (rename_formula f B)):
 derives G B.
Proof.
 assert (D:derives G (ArithmeticUniformRawReplacement.inputs (syntax_bound S) (syntax_table S) (worker_bound S) (worker_table S) (p 0) (p 1) (p 2) (p 3) (p 4))) by (get H).
 assert (V:derives G (ArithmeticFusedZeroReentry.reserve N (p 0))) by (get H).
 assert (MN:derives G (conditions N)) by (get H).
 eapply ex_elim;[exact (ArithmeticUniformRawTransfer.total G _ _ _ _ _ _ _ _ _ _ _ _ _ D (original_model G N MN) MT (and_left _ _ _ V) (reflexive G _))|].
 apply (C _ Datatypes.S (Var 0));[apply ArithmeticSourceModelWitnesses.under_binder|].
 pose proof (renaming _ _ Datatypes.S MT) as RT;unfold ArithmeticFusedZeroReplaySyntax.raw_model in RT;rewrite ArithmeticRawReplacementProgram.model_rename in RT;cbn [rename_term] in RT;rewrite !ArithmeticUniformRawReplacement.size_rename in RT.
 unfold ordinary;apply and_intro;[apply under;exact RT|unfold acted;rewrite <-ArithmeticUniformRawReplacement.size_rename;apply here].
Defined.
Lemma parameters_comp P f g:rename_parameters g (rename_parameters f P)=rename_parameters (fun z=>g (f z)) P.
Proof. unfold rename_parameters;rewrite map_parameters_compose;apply map_parameters_ext;intro x;apply rename_term_comp. Qed.
Definition open_raw G S N p B (H:derives G (request S N p))
 (C:forall J f T u,ArithmeticSourceModelWitnesses.extends G J f->derives J (ordinary (rename_parameters f N) (acted f p) T u)->derives J (rename_formula f B)):derives G B.
Proof.
 eapply ex_elim;[exact (ArithmeticRawReplacementProgram.exists_model G (ArithmeticUniformRawReplacement.size (p 0)) (syntax_table N) (Succ (syntax_bound N)) (Succ (ArithmeticUniformRawReplacement.size (p 0))))|].
 pose proof (renaming _ _ Datatypes.S H) as HH;rewrite request_rename in HH.
 eapply (with_table _ (rename_parameters Datatypes.S S) (rename_parameters Datatypes.S N) (acted Datatypes.S p) (Var 0));[apply under;exact HH|
 unfold ArithmeticFusedZeroReplaySyntax.raw_model,acted;rewrite <-ArithmeticUniformRawReplacement.size_rename;eapply and_right;apply here|].
 intros J f u m O;unfold shift_formula;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 apply (C J (fun i=>f (Datatypes.S i)) (rename_term f (Var 0)) u).
 - eapply ArithmeticSourceStageSelection.compose;[apply ArithmeticSourceModelWitnesses.under_binder|exact m].
 - unfold ordinary in *;unfold acted in *;rewrite parameters_comp in O;repeat rewrite rename_term_comp in O;exact O.
Defined.
End ArithmeticPositiveBinderReplay.
Print Assumptions ArithmeticPositiveBinderReplay.replay.
Print Assumptions ArithmeticPositiveBinderReplay.open_raw.
