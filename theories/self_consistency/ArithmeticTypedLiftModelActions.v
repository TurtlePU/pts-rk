(** Bounded formulas and syntactic actions for the actual acyclic lift models. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ArithmeticFormulaActions ArithmeticCallSyntax ArithmeticHornModelSubstitution ArithmeticWorkerConstructionModelActions ArithmeticHereditaryNormalSetup ArithmeticNormalEnvironmentBounds ArithmeticNormalEnvironmentShiftSyntax ArithmeticNormalCallBounds ArithmeticNormalizedProgram ArithmeticEnvironmentInvariantProgram ArithmeticTypedLiftSetup ArithmeticTypingShiftModelActions ArithmeticTypingShiftSetup ArithmeticTypedReplacementLift ArithmeticContextLookupModelSyntax ArithmeticTypedLiftModelLimits ArithmeticTypingShiftModelLimits ArithmeticTypedModelSyntax ArithmeticWorkerConstructionSetup ArithmeticWorkerConstructionLimits ArithmeticWorkerConstructionLimitActions ArithmeticHereditaryNaturalitySetup.
Module ArithmeticTypedLiftModelActions.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticHornModelSubstitution.ArithmeticHornModelSubstitution ArithmeticTypedLiftModelLimits.ArithmeticTypedLiftModelLimits.
Lemma normal_conditions_bounded P : bounded (ArithmeticHereditaryNormalSetup.conditions P).
Proof.
 unfold ArithmeticHereditaryNormalSetup.conditions.
 apply bounded_and;[apply original_model_bounded|].
 apply bounded_and;[apply ArithmeticWorkerConstructionModelActions.normalized_bounded|].
 apply bounded_and;[apply hereditary_model_bounded|].
 apply bounded_and;[apply ArithmeticEnvironmentInvariantProgram.model_bounded|].
 unfold ArithmeticNormalEnvironmentBounds.cover,ArithmeticNormalEnvironmentShiftSyntax.bounds;
 repeat apply bounded_and;constructor.
Qed.
Lemma normal_conditions_subst P f : subst_formula f (ArithmeticHereditaryNormalSetup.conditions P)=
 ArithmeticHereditaryNormalSetup.conditions (ArithmeticHereditaryNormalSetup.subst_parameters f P).
Proof.
 unfold ArithmeticHereditaryNormalSetup.conditions,ArithmeticNormalEnvironmentBounds.cover,
 ArithmeticNormalEnvironmentShiftSyntax.bounds,ArithmeticNormalCallBounds.both_head,ArithmeticNormalizedProgram.query.
 cbn [subst_formula];rewrite !original_model_subst,!ArithmeticWorkerConstructionModelActions.normalized_subst,
 !hereditary_model_subst,!ArithmeticEnvironmentInvariantProgram.model_subst,!invoke_subst;reflexivity.
Qed.
Lemma conditions_bounded H : bounded (ArithmeticTypedLiftSetup.conditions H).
Proof.
 unfold ArithmeticTypedLiftSetup.conditions.
 apply bounded_and;[apply normal_conditions_bounded|].
 apply bounded_and;[apply ArithmeticTypingShiftModelActions.conditions_bounded|].
 apply bounded_and;[constructor|].
 apply bounded_and;[constructor|].
 apply bounded_and;[apply normal_conditions_bounded|].
 apply bounded_and;[constructor|].
 apply bounded_and;[constructor|].
 apply bounded_and;[apply ArithmeticWorkerConstructionModelActions.conditions_bounded|].
 apply bounded_and;[apply ArithmeticTypingShiftModelActions.conditions_bounded|].
 apply bounded_and;[apply normal_conditions_bounded|].
 apply bounded_and;[constructor|].
 apply bounded_and;[constructor|].
 apply bounded_and;[constructor|].
 apply bounded_and;[constructor|].
 apply bounded_and;[constructor|].
 apply bounded_and;[constructor|].
 apply bounded_and;[constructor|].
 apply bounded_and;[constructor|].
 apply bounded_and;[constructor|].
 apply bounded_and;[constructor|].
 apply bounded_and;[constructor|].
 constructor.
Qed.
Lemma conditions_subst H f : subst_formula f (ArithmeticTypedLiftSetup.conditions H)=
 ArithmeticTypedLiftSetup.conditions (ArithmeticTypedLiftSetup.subst_parameters f H).
Proof.
 unfold ArithmeticTypedLiftSetup.conditions;cbn [subst_formula].
 rewrite !normal_conditions_subst,!ArithmeticTypingShiftModelActions.conditions_subst,
 ArithmeticWorkerConstructionModelActions.conditions_subst,ArithmeticContextLookupModelSyntax.completion_limit_subst.
 reflexivity.
Qed.
Lemma source_seed_rename P f : rename_term f (source_seed P)=source_seed (ArithmeticHereditaryNormalSetup.rename_parameters f P).
Proof. unfold source_seed;cbn [rename_term];reflexivity. Qed.
Lemma enlarged_seed_rename P Q S f : rename_term f (enlarged_seed P Q S)=enlarged_seed (ArithmeticHereditaryNormalSetup.rename_parameters f P) (ArithmeticHereditaryNormalSetup.rename_parameters f Q) (ArithmeticTypingShiftSetup.rename_parameters f S).
Proof. unfold enlarged_seed;cbn [rename_term];reflexivity. Qed.
Lemma target_seed_rename P V f : rename_term f (target_seed P V)=target_seed (ArithmeticHereditaryNormalSetup.rename_parameters f P) (ArithmeticWorkerConstructionSetup.rename_parameters f V).
Proof. unfold target_seed;cbn [rename_term];reflexivity. Qed.
Lemma new_source_seed_rename S V f : rename_term f (new_source_seed S V)=new_source_seed (ArithmeticTypingShiftSetup.rename_parameters f S) (ArithmeticWorkerConstructionSetup.rename_parameters f V).
Proof. unfold new_source_seed;cbn [rename_term];rewrite ArithmeticContextLookupModelSyntax.completion_limit_rename;reflexivity. Qed.
Lemma new_target_seed_rename T V f : rename_term f (new_target_seed T V)=new_target_seed (ArithmeticTypingShiftSetup.rename_parameters f T) (ArithmeticWorkerConstructionSetup.rename_parameters f V).
Proof. unfold new_target_seed;cbn [rename_term];reflexivity. Qed.
Lemma source_instance_rename P a f : ArithmeticTypingShiftSetup.rename_parameters f (source_instance P a)=
 source_instance (ArithmeticHereditaryNormalSetup.rename_parameters f P) (fun i=>rename_term f (a i)).
Proof. unfold source_instance;rewrite ?ArithmeticTypingShiftModelLimits.instance_rename,?source_seed_rename,?enlarged_seed_rename,?target_seed_rename,?new_source_seed_rename,?new_target_seed_rename;reflexivity. Qed.
Lemma enlarged_instance_rename P Q a f : ArithmeticHereditaryNormalSetup.rename_parameters f (enlarged_instance P Q a)=
 enlarged_instance (ArithmeticHereditaryNormalSetup.rename_parameters f P) (ArithmeticHereditaryNormalSetup.rename_parameters f Q) (fun i=>rename_term f (a i)).
Proof. unfold enlarged_instance;rewrite ?ArithmeticTypedModelSyntax.instance_rename,?source_seed_rename,?enlarged_seed_rename,?target_seed_rename,?new_source_seed_rename,?new_target_seed_rename,?source_instance_rename;reflexivity. Qed.
Lemma worker_instance_rename P Q a f : ArithmeticWorkerConstructionSetup.rename_parameters f (worker_instance P Q a)=
 worker_instance (ArithmeticHereditaryNormalSetup.rename_parameters f P) (ArithmeticHereditaryNormalSetup.rename_parameters f Q) (fun i=>rename_term f (a i)).
Proof. unfold worker_instance;rewrite ?ArithmeticWorkerConstructionLimitActions.instance_rename,?source_seed_rename,?enlarged_seed_rename,?target_seed_rename,?new_source_seed_rename,?new_target_seed_rename,?source_instance_rename,?enlarged_instance_rename;reflexivity. Qed.
Lemma target_instance_rename P Q a f : ArithmeticTypingShiftSetup.rename_parameters f (target_instance P Q a)=
 target_instance (ArithmeticHereditaryNormalSetup.rename_parameters f P) (ArithmeticHereditaryNormalSetup.rename_parameters f Q) (fun i=>rename_term f (a i)).
Proof. unfold target_instance;rewrite ?ArithmeticTypingShiftModelLimits.instance_rename,?source_seed_rename,?enlarged_seed_rename,?target_seed_rename,?new_source_seed_rename,?new_target_seed_rename,?source_instance_rename,?enlarged_instance_rename,?worker_instance_rename;reflexivity. Qed.
Lemma new_source_instance_rename P Q a f : ArithmeticHereditaryNormalSetup.rename_parameters f (new_source_instance P Q a)=
 new_source_instance (ArithmeticHereditaryNormalSetup.rename_parameters f P) (ArithmeticHereditaryNormalSetup.rename_parameters f Q) (fun i=>rename_term f (a i)).
Proof. unfold new_source_instance;rewrite ?ArithmeticTypedModelSyntax.instance_rename,?source_seed_rename,?enlarged_seed_rename,?target_seed_rename,?new_source_seed_rename,?new_target_seed_rename,?source_instance_rename,?enlarged_instance_rename,?worker_instance_rename,?target_instance_rename;reflexivity. Qed.
Lemma new_target_instance_rename P Q a f : ArithmeticHereditaryNormalSetup.rename_parameters f (new_target_instance P Q a)=
 new_target_instance (ArithmeticHereditaryNormalSetup.rename_parameters f P) (ArithmeticHereditaryNormalSetup.rename_parameters f Q) (fun i=>rename_term f (a i)).
Proof. unfold new_target_instance;rewrite ?ArithmeticTypedModelSyntax.instance_rename,?source_seed_rename,?enlarged_seed_rename,?target_seed_rename,?new_source_seed_rename,?new_target_seed_rename,?source_instance_rename,?enlarged_instance_rename,?worker_instance_rename,?target_instance_rename,?new_source_instance_rename;reflexivity. Qed.
Lemma instance_rename P Q a f : ArithmeticTypedLiftSetup.rename_parameters f (instance P Q a)=instance (ArithmeticHereditaryNormalSetup.rename_parameters f P) (ArithmeticHereditaryNormalSetup.rename_parameters f Q) (fun i=>rename_term f (a i)).
Proof. unfold instance,ArithmeticTypedLiftSetup.rename_parameters,ArithmeticTypedLiftSetup.map_parameters;cbn [ArithmeticTypedLiftSetup.old_source ArithmeticTypedLiftSetup.source_transport ArithmeticTypedLiftSetup.new_source ArithmeticTypedLiftSetup.worker ArithmeticTypedLiftSetup.target_transport ArithmeticTypedLiftSetup.new_target];change (ArithmeticTypedLiftSetup.TypedLiftParameters (ArithmeticHereditaryNormalSetup.rename_parameters f P) (ArithmeticTypingShiftSetup.rename_parameters f (source_instance P a)) (ArithmeticHereditaryNormalSetup.rename_parameters f (new_source_instance P Q a)) (ArithmeticWorkerConstructionSetup.rename_parameters f (worker_instance P Q a)) (ArithmeticTypingShiftSetup.rename_parameters f (target_instance P Q a)) (ArithmeticHereditaryNormalSetup.rename_parameters f (new_target_instance P Q a))=instance (ArithmeticHereditaryNormalSetup.rename_parameters f P) (ArithmeticHereditaryNormalSetup.rename_parameters f Q) (fun i=>rename_term f (a i)));rewrite ?source_instance_rename,?enlarged_instance_rename,?worker_instance_rename,?target_instance_rename,?new_source_instance_rename,?new_target_instance_rename;reflexivity. Qed.
Lemma source_seed_subst P f : subst_term f (source_seed P)=source_seed (ArithmeticHereditaryNormalSetup.subst_parameters f P).
Proof. unfold source_seed;cbn [subst_term];reflexivity. Qed.
Lemma enlarged_seed_subst P Q S f : subst_term f (enlarged_seed P Q S)=enlarged_seed (ArithmeticHereditaryNormalSetup.subst_parameters f P) (ArithmeticHereditaryNormalSetup.subst_parameters f Q) (ArithmeticTypingShiftSetup.subst_parameters f S).
Proof. unfold enlarged_seed;cbn [subst_term];reflexivity. Qed.
Lemma target_seed_subst P V f : subst_term f (target_seed P V)=target_seed (ArithmeticHereditaryNormalSetup.subst_parameters f P) (ArithmeticWorkerConstructionSetup.subst_parameters f V).
Proof. unfold target_seed;cbn [subst_term];reflexivity. Qed.
Lemma new_source_seed_subst S V f : subst_term f (new_source_seed S V)=new_source_seed (ArithmeticTypingShiftSetup.subst_parameters f S) (ArithmeticWorkerConstructionSetup.subst_parameters f V).
Proof. unfold new_source_seed;cbn [subst_term];rewrite ArithmeticContextLookupModelSyntax.completion_limit_subst;reflexivity. Qed.
Lemma new_target_seed_subst T V f : subst_term f (new_target_seed T V)=new_target_seed (ArithmeticTypingShiftSetup.subst_parameters f T) (ArithmeticWorkerConstructionSetup.subst_parameters f V).
Proof. unfold new_target_seed;cbn [subst_term];reflexivity. Qed.
Lemma source_instance_subst P a f : ArithmeticTypingShiftSetup.subst_parameters f (source_instance P a)=
 source_instance (ArithmeticHereditaryNormalSetup.subst_parameters f P) (fun i=>subst_term f (a i)).
Proof. unfold source_instance;rewrite ?ArithmeticTypingShiftModelLimits.instance_subst,?source_seed_subst,?enlarged_seed_subst,?target_seed_subst,?new_source_seed_subst,?new_target_seed_subst;reflexivity. Qed.
Lemma enlarged_instance_subst P Q a f : ArithmeticHereditaryNormalSetup.subst_parameters f (enlarged_instance P Q a)=
 enlarged_instance (ArithmeticHereditaryNormalSetup.subst_parameters f P) (ArithmeticHereditaryNormalSetup.subst_parameters f Q) (fun i=>subst_term f (a i)).
Proof. unfold enlarged_instance;rewrite ?ArithmeticTypedModelSyntax.instance_subst,?source_seed_subst,?enlarged_seed_subst,?target_seed_subst,?new_source_seed_subst,?new_target_seed_subst,?source_instance_subst;reflexivity. Qed.
Lemma worker_instance_subst P Q a f : ArithmeticWorkerConstructionSetup.subst_parameters f (worker_instance P Q a)=
 worker_instance (ArithmeticHereditaryNormalSetup.subst_parameters f P) (ArithmeticHereditaryNormalSetup.subst_parameters f Q) (fun i=>subst_term f (a i)).
Proof. unfold worker_instance;rewrite ?ArithmeticWorkerConstructionLimitActions.instance_subst,?source_seed_subst,?enlarged_seed_subst,?target_seed_subst,?new_source_seed_subst,?new_target_seed_subst,?source_instance_subst,?enlarged_instance_subst;reflexivity. Qed.
Lemma target_instance_subst P Q a f : ArithmeticTypingShiftSetup.subst_parameters f (target_instance P Q a)=
 target_instance (ArithmeticHereditaryNormalSetup.subst_parameters f P) (ArithmeticHereditaryNormalSetup.subst_parameters f Q) (fun i=>subst_term f (a i)).
Proof. unfold target_instance;rewrite ?ArithmeticTypingShiftModelLimits.instance_subst,?source_seed_subst,?enlarged_seed_subst,?target_seed_subst,?new_source_seed_subst,?new_target_seed_subst,?source_instance_subst,?enlarged_instance_subst,?worker_instance_subst;reflexivity. Qed.
Lemma new_source_instance_subst P Q a f : ArithmeticHereditaryNormalSetup.subst_parameters f (new_source_instance P Q a)=
 new_source_instance (ArithmeticHereditaryNormalSetup.subst_parameters f P) (ArithmeticHereditaryNormalSetup.subst_parameters f Q) (fun i=>subst_term f (a i)).
Proof. unfold new_source_instance;rewrite ?ArithmeticTypedModelSyntax.instance_subst,?source_seed_subst,?enlarged_seed_subst,?target_seed_subst,?new_source_seed_subst,?new_target_seed_subst,?source_instance_subst,?enlarged_instance_subst,?worker_instance_subst,?target_instance_subst;reflexivity. Qed.
Lemma new_target_instance_subst P Q a f : ArithmeticHereditaryNormalSetup.subst_parameters f (new_target_instance P Q a)=
 new_target_instance (ArithmeticHereditaryNormalSetup.subst_parameters f P) (ArithmeticHereditaryNormalSetup.subst_parameters f Q) (fun i=>subst_term f (a i)).
Proof. unfold new_target_instance;rewrite ?ArithmeticTypedModelSyntax.instance_subst,?source_seed_subst,?enlarged_seed_subst,?target_seed_subst,?new_source_seed_subst,?new_target_seed_subst,?source_instance_subst,?enlarged_instance_subst,?worker_instance_subst,?target_instance_subst,?new_source_instance_subst;reflexivity. Qed.
Lemma instance_subst P Q a f : ArithmeticTypedLiftSetup.subst_parameters f (instance P Q a)=instance (ArithmeticHereditaryNormalSetup.subst_parameters f P) (ArithmeticHereditaryNormalSetup.subst_parameters f Q) (fun i=>subst_term f (a i)).
Proof. unfold instance,ArithmeticTypedLiftSetup.subst_parameters,ArithmeticTypedLiftSetup.map_parameters;cbn [ArithmeticTypedLiftSetup.old_source ArithmeticTypedLiftSetup.source_transport ArithmeticTypedLiftSetup.new_source ArithmeticTypedLiftSetup.worker ArithmeticTypedLiftSetup.target_transport ArithmeticTypedLiftSetup.new_target];change (ArithmeticTypedLiftSetup.TypedLiftParameters (ArithmeticHereditaryNormalSetup.subst_parameters f P) (ArithmeticTypingShiftSetup.subst_parameters f (source_instance P a)) (ArithmeticHereditaryNormalSetup.subst_parameters f (new_source_instance P Q a)) (ArithmeticWorkerConstructionSetup.subst_parameters f (worker_instance P Q a)) (ArithmeticTypingShiftSetup.subst_parameters f (target_instance P Q a)) (ArithmeticHereditaryNormalSetup.subst_parameters f (new_target_instance P Q a))=instance (ArithmeticHereditaryNormalSetup.subst_parameters f P) (ArithmeticHereditaryNormalSetup.subst_parameters f Q) (fun i=>subst_term f (a i)));rewrite ?source_instance_subst,?enlarged_instance_subst,?worker_instance_subst,?target_instance_subst,?new_source_instance_subst,?new_target_instance_subst;reflexivity. Qed.
End ArithmeticTypedLiftModelActions.
Print Assumptions ArithmeticTypedLiftModelActions.conditions_bounded.
Print Assumptions ArithmeticTypedLiftModelActions.instance_subst.
