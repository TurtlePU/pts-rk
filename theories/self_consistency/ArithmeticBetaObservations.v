(** A checked readback and an independently checked pass history with the same input can be compared in one finite contextual reduction graph. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticInductionSyntax ArithmeticFormulaActions ArithmeticDomainSyntax ArithmeticCheckerFacts ArithmeticNormalizedFacts ArithmeticReadbackScopeSyntax ArithmeticNormalizedProgram
 ArithmeticContextualBeta ArithmeticContextualBetaCarrier ArithmeticContextualBetaRules ArithmeticReadbackBetaReduction ArithmeticParallelTraceReduction ArithmeticBetaFoldSyntax
 ArithmeticWorkerBodyParallelProgram ArithmeticNormalHistorySyntax ArithmeticTermTowerBounds ArithmeticFiniteSetActions ArithmeticOriginalModelExistence ArithmeticSourceModelWitnesses
 ArithmeticFusedZeroFrameProvider ArithmeticStandardProgressSetup ArithmeticModelCarrier ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticSuccessorDeductions.
Module ArithmeticBetaObservations.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions.
Local Abbreviation reach:=ArithmeticWorkerBodyParallelProgram.pass.
Local Abbreviation star:=ArithmeticContextualBeta.model.
Local Abbreviation cap:=ArithmeticFiniteSetActions.capacity.
Local Abbreviation extends:=ArithmeticSourceModelWitnesses.extends.
Record parameters:=Parameters { vp:term; path:term; bp:term; rp:term; norms:term; norm_size:term; vr:term; br:term; rr:term; reads:term; n:term; source:term; endpoint:term; value:term; rounds:term; history:term; witness:term }.
Definition map_fields f P:=Parameters (f (vp P)) (f (path P)) (f (bp P)) (f (rp P)) (f (norms P)) (f (norm_size P)) (f (vr P)) (f (br P)) (f (rr P)) (f (reads P)) (f (n P)) (f (source P)) (f (endpoint P)) (f (value P)) (f (rounds P)) (f (history P)) (f (witness P)).
Local Abbreviation ren f:=(map_fields (rename_term f)).
Definition syntax_limit P:=Add (bp P) (br P).
Definition reach_limit P:=Add (ArithmeticBetaFoldSyntax.ceiling (vp P)) (ArithmeticContextualBetaRules.budget (vr P)).
Definition data q P:=And (ArithmeticCheckerFacts.model (bp P) (rp P) (Succ (bp P))) (And (ArithmeticCheckerFacts.model (br P) (rr P) (Succ (br P)))
 (And (ArithmeticWorkerBodyParallelProgram.model (vp P) (rp P) (Succ (bp P)) (norms P) (norm_size P) (path P))
 (And (ArithmeticNormalizedFacts.model (vr P) (rr P) (Succ (br P)) (reads P) (Succ (vr P)))
 (And (Le (n P) (vp P)) (And (Le (source P) (vp P)) (And (Le (endpoint P) (ArithmeticNormalHistorySyntax.storage (vp P)))
 (And (ArithmeticNormalHistorySyntax.history (vp P) (path P) (n P) (source P) (endpoint P) (rounds P) (history P))
 (ArithmeticNormalizedFacts.fact (reads P) (Succ (vr P)) (ArithmeticReadbackScopeSyntax.operation q) [n P;source P;witness P;value P])))))))).
Definition models P R Z:=And (ArithmeticCheckerFacts.model (syntax_limit P) R (Succ (syntax_limit P)))
 (star (reach_limit P) R (Succ (syntax_limit P)) (norms P) (norm_size P) Z).
Definition ends P Z:=And (reach (reach_limit P) Z (n P) (source P) (endpoint P)) (reach (reach_limit P) Z (n P) (source P) (value P)).
Lemma reach_limit_rename P g:rename_term g (reach_limit P)=reach_limit (ren g P).
Proof. unfold reach_limit,ArithmeticContextualBetaRules.budget;cbn [rename_term];rewrite ArithmeticBetaFoldSyntax.ceiling_rename,ArithmeticTermTowerBounds.iterate_rename;reflexivity. Qed.
Lemma data_rename q P g:rename_formula g (data q P)=data q (ren g P).
Proof. unfold data;cbn [rename_formula];rewrite !ArithmeticCheckerFacts.model_rename,ArithmeticNormalizedFacts.model_rename,
 ArithmeticWorkerBodyParallelProgram.model_rename,ArithmeticNormalHistorySyntax.storage_rename,ArithmeticNormalHistorySyntax.history_rename,ArithmeticNormalizedFacts.fact_rename;reflexivity. Qed.
Lemma models_rename P R Z g:rename_formula g (models P R Z)=models (ren g P) (rename_term g R) (rename_term g Z).
Proof. unfold models,syntax_limit;cbn [rename_formula];rewrite ArithmeticCheckerFacts.model_rename,ArithmeticContextualBeta.model_rename,reach_limit_rename;reflexivity. Qed.
Lemma ends_rename P Z g:rename_formula g (ends P Z)=ends (ren g P) (rename_term g Z).
Proof. unfold ends;cbn [rename_formula];rewrite !ArithmeticWorkerBodyParallelProgram.pass_rename,!reach_limit_rename;reflexivity. Qed.
Definition choose_star G W R m T d X (use:forall K g Z,extends G K g->derives K (Le Z (cap (Succ (rename_term g W))))->
 derives K (star (rename_term g W) (rename_term g R) (rename_term g m) (rename_term g T) (rename_term g d) Z)->derives K (rename_formula g X)):derives G X.
Proof. eapply ex_elim;[apply (ArithmeticContextualBeta.exists_model G W R m T d)|]. eapply (use _ Datatypes.S (Var 0));[apply ArithmeticSourceModelWitnesses.under_binder|eapply and_left;apply here|eapply and_right;apply here]. Defined.
Local Ltac field H i:=lazymatch i with 0=>eapply and_left;exact H|Datatypes.S ?j=>let K:=constr:(and_right _ _ _ H) in field K j end.
Definition traced G q P R Z (H:derives G (data q P)) (M:derives G (models P R Z)):
 derives G (reach (reach_limit P) Z (n P) (source P) (endpoint P)).
Proof. apply (choose_star G (ArithmeticBetaFoldSyntax.ceiling (vp P)) (rp P) (Succ (bp P)) (norms P) (norm_size P));intros K g A mv B KA.
 pose proof (mv _ H) as H1;rewrite data_rename in H1;pose proof (mv _ M) as M1;rewrite models_rename in M1.
 rewrite ArithmeticWorkerBodyParallelProgram.pass_rename,reach_limit_rename;rewrite ArithmeticBetaFoldSyntax.ceiling_rename in KA.
 eapply ArithmeticContextualBetaCarrier.lift;[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticSuccessorDeductions.successor_monotone,ArithmeticAdditionCancellation.extend_right|
 eapply ArithmeticModelCarrier.original_included;[apply ArithmeticAdditionCancellation.extend_right|field H1 0|eapply and_left;exact M1]|
 apply reflexive|apply ArithmeticStandardProgressSetup.included_identity|exact KA|eapply and_right;exact M1|].
 eapply ArithmeticParallelTraceReduction.collapse;[field H1 2|exact KA|field H1 4|field H1 5|field H1 6|field H1 7].
Defined.
Definition observed G q P R Z (H:derives G (data q P)) (M:derives G (models P R Z)):
 derives G (reach (reach_limit P) Z (n P) (source P) (value P)).
Proof. apply (choose_star G (ArithmeticContextualBetaRules.budget (vr P)) (rr P) (Succ (br P)) (norms P) (norm_size P));intros K g A mv B KA.
 pose proof (mv _ H) as H1;rewrite data_rename in H1;pose proof (mv _ M) as M1;rewrite models_rename in M1.
 rewrite ArithmeticWorkerBodyParallelProgram.pass_rename,reach_limit_rename;unfold ArithmeticContextualBetaRules.budget in KA;rewrite ArithmeticTermTowerBounds.iterate_rename in KA.
 eapply ArithmeticContextualBetaCarrier.lift;[apply ArithmeticDigitBounds.extend_left|apply ArithmeticSuccessorDeductions.successor_monotone,ArithmeticDigitBounds.extend_left|
 eapply ArithmeticModelCarrier.original_included;[apply ArithmeticDigitBounds.extend_left|field H1 1|eapply and_left;exact M1]|
 apply reflexive|apply ArithmeticStandardProgressSetup.included_identity|exact KA|eapply and_right;exact M1|].
 eapply (ArithmeticReadbackBetaReduction.read _ q);[exact KA|apply reflexive|field H1 3|do 8 eapply and_right;exact H1].
Defined.
Definition realize G q P R Z (H:derives G (data q P)) (M:derives G (models P R Z)):derives G (ends P Z).
Proof. apply and_intro;[exact (traced G q P R Z H M)|exact (observed G q P R Z H M)]. Defined.
Definition after_syntax G q P R X (H:derives G (data q P)) (MR:derives G (ArithmeticCheckerFacts.model (syntax_limit P) R (Succ (syntax_limit P))))
 (use:forall K g Z,extends G K g->derives K (models (ren g P) (rename_term g R) Z)->derives K (ends (ren g P) Z)->derives K (rename_formula g X)):derives G X.
Proof. apply (choose_star G (reach_limit P) R (Succ (syntax_limit P)) (norms P) (norm_size P));intros K g Z mv B M.
 pose proof (mv _ MR) as MR1;rewrite ArithmeticCheckerFacts.model_rename in MR1;rewrite reach_limit_rename in M.
 assert (J:derives K (models (ren g P) (rename_term g R) Z)) by (apply and_intro;[exact MR1|exact M]).
 eapply use;[exact mv|exact J|eapply realize;[pose proof (mv _ H) as H1;rewrite data_rename in H1;exact H1|exact J]].
Defined.
Theorem construct G q P X (H:derives G (data q P))
 (use:forall K g R Z,extends G K g->derives K (models (ren g P) R Z)->derives K (ends (ren g P) Z)->derives K (rename_formula g X)):derives G X.
Proof. eapply ex_elim;[apply (ArithmeticOriginalModelExistence.exists_model G (syntax_limit P) (Succ (syntax_limit P)))|].
 pose proof (renaming _ _ Datatypes.S H) as H1;rewrite data_rename in H1.
 match goal with |-derives ?K _=>
 eapply (after_syntax K q (ren Datatypes.S P) (Var 0));[apply under;exact H1|eapply and_right;apply here|];
 intros J g Z mv M E;unfold shift_formula;rewrite ArithmeticDomainSyntax.rename_formula_comp;
 apply (use J (fun i=>g (Datatypes.S i)) (rename_term g (Var 0)) Z);
 [exact (ArithmeticFusedZeroFrameProvider.compose _ _ _ _ _ (ArithmeticSourceModelWitnesses.under_binder _ _) mv)| |];
 replace (ren (fun i=>g (Datatypes.S i)) P) with (ren g (ren Datatypes.S P)) by (destruct P;unfold map_fields;cbn;rewrite !rename_term_comp;reflexivity);assumption
 end. Qed.
End ArithmeticBetaObservations.
Print Assumptions ArithmeticBetaObservations.construct.
