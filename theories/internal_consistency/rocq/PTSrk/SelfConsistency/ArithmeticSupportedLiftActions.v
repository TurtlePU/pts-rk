(** Renaming preserves the selected binder instances and the independent
    data/resource counters, allowing internal model-witness elimination. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ArithmeticFormulaActions ArithmeticCallSyntax
 ArithmeticBoundedWorkerLimitActions ArithmeticTypingOffsetLimitActions ArithmeticHereditaryNormalSetup
 ArithmeticBoundedWorkerSetup ArithmeticTypingOffsetParameters ArithmeticPolynomialWorkerScope ArithmeticSerializationBounds
 ArithmeticJointWorkerDataGuards ArithmeticJointWorkerHelperModels ArithmeticJointWorkerHelpers
 ArithmeticJointWorkerIteration ArithmeticJointWorkerReserve ArithmeticPolynomialTermEnvelope
 ArithmeticAffineIterationEnvelope ArithmeticReplacementCodeBudget ArithmeticTermTowerBounds
 ArithmeticTypedModelSyntax ArithmeticSupportedLiftNumerics ArithmeticSupportedLiftInstances.
Module ArithmeticSupportedLiftActions.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticSupportedLiftNumerics.ArithmeticSupportedLiftNumerics
 ArithmeticSupportedLiftInstances.ArithmeticSupportedLiftInstances.
Lemma lookup_limit_rename D f : rename_term f (lookup_limit D)=lookup_limit (rename_term f D).
Proof. unfold lookup_limit;rewrite invoke_rename;cbn [map];rewrite ArithmeticBoundedWorkerLimitActions.binary_rename;reflexivity. Qed.
Lemma floor_rename D h f : rename_term f (floor D h)=floor (rename_term f D) (rename_term f h).
Proof. unfold floor;cbn [rename_term];rewrite lookup_limit_rename,invoke_rename,
 ArithmeticSerializationBounds.limit_rename,ArithmeticPolynomialWorkerScope.capacity_rename;reflexivity. Qed.
Lemma selected_rename C R N h V D a f : ArithmeticTypingOffsetParameters.rename_parameters f (selected C R N h V D a)=
 selected (rename_term f C) (rename_term f R) (rename_term f N) (rename_term f h) (rename_term f V) (rename_term f D)
 (fun i=>rename_term f (a i)).
Proof. unfold selected;rewrite ArithmeticTypingOffsetLimitActions.instance_rename,floor_rename;reflexivity. Qed.
Lemma worker_rename N L a f : ArithmeticBoundedWorkerSetup.rename_parameters f (worker N L a)=
 worker (ArithmeticHereditaryNormalSetup.rename_parameters f N) (rename_term f L) (fun i=>rename_term f (a i)).
Proof. unfold worker;rewrite ArithmeticBoundedWorkerLimitActions.instance_rename;reflexivity. Qed.
Lemma output_rename N L C a f : ArithmeticHereditaryNormalSetup.rename_parameters f (output N L C a)=
 output (ArithmeticHereditaryNormalSetup.rename_parameters f N) (rename_term f L) (rename_term f C) (fun i=>rename_term f (a i)).
Proof.
 unfold output,ArithmeticJointWorkerHelpers.instance,ArithmeticHereditaryNormalSetup.rename_parameters,
 ArithmeticHereditaryNormalSetup.map_parameters.
 cbn [ArithmeticHereditaryNormalSetup.syntax_bound ArithmeticHereditaryNormalSetup.normal_bound
 ArithmeticHereditaryNormalSetup.worker_bound ArithmeticHereditaryNormalSetup.entry_bound
 ArithmeticHereditaryNormalSetup.syntax_table ArithmeticHereditaryNormalSetup.normal_table
 ArithmeticHereditaryNormalSetup.worker_table ArithmeticHereditaryNormalSetup.entry_table].
 rewrite ArithmeticJointWorkerHelperModels.syntax_rename,ArithmeticJointWorkerHelperModels.normal_rename,
 ArithmeticJointWorkerHelperModels.entry_rename,!ArithmeticJointWorkerDataGuards.next_data_rename;reflexivity.
Qed.
Lemma rate_rename f : rename_term f ArithmeticJointWorkerIteration.rate=ArithmeticJointWorkerIteration.rate.
Proof. unfold ArithmeticJointWorkerIteration.rate,ArithmeticPolynomialTermEnvelope.affine_rate;apply numeral_rename. Qed.
Lemma budget_rename b i f : rename_term f (ArithmeticJointWorkerIteration.budget b i)=
 ArithmeticJointWorkerIteration.budget (rename_term f b) (rename_term f i).
Proof. unfold ArithmeticJointWorkerIteration.budget;rewrite ArithmeticAffineIterationEnvelope.value_rename,rate_rename;reflexivity. Qed.
Lemma data_limit_rename b h f : rename_term f (ArithmeticJointWorkerReserve.data_limit b h)=
 ArithmeticJointWorkerReserve.data_limit (rename_term f b) (rename_term f h).
Proof. unfold ArithmeticJointWorkerReserve.data_limit;cbn [rename_term];rewrite budget_rename;reflexivity. Qed.
Lemma increment_rename b h f : rename_term f (ArithmeticJointWorkerReserve.increment b h)=
 ArithmeticJointWorkerReserve.increment (rename_term f b) (rename_term f h).
Proof. unfold ArithmeticJointWorkerReserve.increment;rewrite ArithmeticTermTowerBounds.iterate_rename,data_limit_rename;reflexivity. Qed.
Lemma helper_limit_rename B b h i f : rename_term f (ArithmeticJointWorkerReserve.helper_limit B b h i)=
 ArithmeticJointWorkerReserve.helper_limit (rename_term f B) (rename_term f b) (rename_term f h) (rename_term f i).
Proof. unfold ArithmeticJointWorkerReserve.helper_limit,ArithmeticJointWorkerHelpers.reserve;
 cbn [rename_term];rewrite increment_rename;reflexivity. Qed.
Lemma helpers_rename B b h i N f : rename_formula f (ArithmeticJointWorkerReserve.helpers B b h i N)=
 ArithmeticJointWorkerReserve.helpers (rename_term f B) (rename_term f b) (rename_term f h) (rename_term f i)
 (ArithmeticHereditaryNormalSetup.rename_parameters f N).
Proof. unfold ArithmeticJointWorkerReserve.helpers;cbn [rename_formula];rewrite helper_limit_rename;reflexivity. Qed.
Lemma helper_syntax_subst Q L U f : subst_term f (ArithmeticJointWorkerHelpers.syntax Q L U)=ArithmeticJointWorkerHelpers.syntax (ArithmeticHereditaryNormalSetup.subst_parameters f Q) (subst_term f L) (subst_term f U).
Proof. unfold ArithmeticJointWorkerHelpers.syntax;cbn [subst_term];rewrite ArithmeticBoundedWorkerLimitActions.completion_limit_subst,ArithmeticTypedModelSyntax.syntax_limit_subst;reflexivity. Qed.
Lemma helper_normal_subst Q U f : subst_term f (ArithmeticJointWorkerHelpers.normal Q U)=ArithmeticJointWorkerHelpers.normal (ArithmeticHereditaryNormalSetup.subst_parameters f Q) (subst_term f U).
Proof. unfold ArithmeticJointWorkerHelpers.normal;cbn [subst_term];rewrite ArithmeticTypedModelSyntax.normal_limit_subst;reflexivity. Qed.
Lemma helper_entry_subst Q U f : subst_term f (ArithmeticJointWorkerHelpers.entry Q U)=ArithmeticJointWorkerHelpers.entry (ArithmeticHereditaryNormalSetup.subst_parameters f Q) (subst_term f U).
Proof. unfold ArithmeticJointWorkerHelpers.entry;cbn [subst_term];rewrite ArithmeticTypedModelSyntax.entry_limit_subst;reflexivity. Qed.
Lemma output_subst N L C a f : ArithmeticHereditaryNormalSetup.subst_parameters f (output N L C a)=
 output (ArithmeticHereditaryNormalSetup.subst_parameters f N) (subst_term f L) (subst_term f C) (fun i=>subst_term f (a i)).
Proof.
 unfold output,ArithmeticJointWorkerHelpers.instance,ArithmeticHereditaryNormalSetup.subst_parameters,
 ArithmeticHereditaryNormalSetup.map_parameters.
 cbn [ArithmeticHereditaryNormalSetup.syntax_bound ArithmeticHereditaryNormalSetup.normal_bound
 ArithmeticHereditaryNormalSetup.worker_bound ArithmeticHereditaryNormalSetup.entry_bound
 ArithmeticHereditaryNormalSetup.syntax_table ArithmeticHereditaryNormalSetup.normal_table
 ArithmeticHereditaryNormalSetup.worker_table ArithmeticHereditaryNormalSetup.entry_table].
 rewrite helper_syntax_subst,helper_normal_subst,
 helper_entry_subst,!ArithmeticJointWorkerDataGuards.next_data_subst;reflexivity.
Qed.
End ArithmeticSupportedLiftActions.
Print Assumptions ArithmeticSupportedLiftActions.selected_rename.
Print Assumptions ArithmeticSupportedLiftActions.output_rename.
Print Assumptions ArithmeticSupportedLiftActions.helpers_rename.
