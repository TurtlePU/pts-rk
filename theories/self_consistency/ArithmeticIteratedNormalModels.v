(** A single internally constructed normal worker model covers every bounded
    depth of the existing iterated-environment construction. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionCancellation
 ArithmeticFormulaActions ArithmeticQuantifierBlocks ArithmeticClauseFormula ArithmeticClauseRenaming
 ArithmeticBoundedQuantifierBlocks ArithmeticBoundedBlockMapping ArithmeticGroundHornSyntax
 ArithmeticIteratedEnvironmentSetup ArithmeticIteratedEnvironmentBounds ArithmeticTypedModelSyntax
 ArithmeticTypedModels ArithmeticHereditaryNormalSetup ArithmeticIteratedNormalSyntax
 ArithmeticTermTowerBounds ArithmeticFiniteSetActions ArithmeticDigitBounds ArithmeticBoundedClauseSyntax.
Module ArithmeticIteratedNormalModels.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax
 ArithmeticIteratedEnvironmentSetup.ArithmeticIteratedEnvironmentSetup.
Definition worker_limit P:=Add (completion_bound P) (Add (target_bound P) (append_bound P)).
Lemma worker_limit_rename P f : rename_term f (worker_limit P)=worker_limit (rename_parameters f P).
Proof. reflexivity. Qed.
Lemma worker_limit_subst P f : subst_term f (worker_limit P)=worker_limit (subst_parameters f P).
Proof. reflexivity. Qed.
Definition instance P R V T A:=ArithmeticTypedModelSyntax.instance (worker_limit P) R V T A.
Lemma instance_rename P R V T A f : ArithmeticHereditaryNormalSetup.rename_parameters f (instance P R V T A)=instance
 (rename_parameters f P) (rename_term f R) (rename_term f V) (rename_term f T) (rename_term f A).
Proof. unfold instance;rewrite ArithmeticTypedModelSyntax.instance_rename;reflexivity. Qed.
Lemma instance_subst P R V T A f : ArithmeticHereditaryNormalSetup.subst_parameters f (instance P R V T A)=instance
 (subst_parameters f P) (subst_term f R) (subst_term f V) (subst_term f T) (subst_term f A).
Proof. unfold instance;rewrite ArithmeticTypedModelSyntax.instance_subst;reflexivity. Qed.
Definition covers G P R V T A : derives G (ArithmeticIteratedNormalSyntax.covers P (instance P R V T A)).
Proof.
 unfold ArithmeticIteratedNormalSyntax.covers,instance,ArithmeticTypedModelSyntax.instance;
 cbn [ArithmeticHereditaryNormalSetup.syntax_bound ArithmeticHereditaryNormalSetup.worker_bound].
 apply and_intro;[eapply transitive;[apply extend_right|apply ArithmeticTypedModelSyntax.syntax_cover]|apply and_intro].
 - eapply transitive;[apply extend_right|apply extend_left].
 - eapply transitive;apply extend_left.
Defined.
Definition point P R V T A:=And (ArithmeticTypedModelSyntax.point (worker_limit P) R V T A)
 (ArithmeticIteratedNormalSyntax.covers P (instance P R V T A)).
Definition package P:=exists_block 4 (ArithmeticTypedModelSyntax.storage (worker_limit P))
 (point (up_parameters 4 P) (Var 3) (Var 2) (Var 1) (Var 0)).
Lemma point_bounded P R V T A : bounded (point P R V T A).
Proof. apply bounded_and;[apply ArithmeticTypedModelSyntax.point_bounded|apply bounded_and;
 [constructor|apply bounded_and;constructor]]. Qed.
Lemma package_bounded P : bounded (package P).
Proof. apply exists_bounded,point_bounded. Qed.
Lemma point_rename P R V T A f : rename_formula f (point P R V T A)=point
 (rename_parameters f P) (rename_term f R) (rename_term f V) (rename_term f T) (rename_term f A).
Proof. unfold point;cbn [rename_formula];rewrite ArithmeticTypedModelSyntax.point_rename,
 ArithmeticIteratedNormalSyntax.covers_rename,instance_rename;reflexivity. Qed.
Lemma point_subst P R V T A f : subst_formula f (point P R V T A)=point
 (subst_parameters f P) (subst_term f R) (subst_term f V) (subst_term f T) (subst_term f A).
Proof. unfold point;cbn [subst_formula];rewrite ArithmeticTypedModelSyntax.point_subst,
 ArithmeticIteratedNormalSyntax.covers_subst,instance_subst;reflexivity. Qed.
Lemma package_rename P f : rename_formula f (package P)=package (rename_parameters f P).
Proof. unfold package;rewrite block_rename,point_rename,up_parameters_rename,
 ArithmeticTypedModelSyntax.storage_rename;reflexivity. Qed.
Definition ready G P R V T A (HP:derives G (point P R V T A)) :
 derives G (ArithmeticHereditaryNormalSetup.conditions (instance P R V T A)).
Proof. exact (ArithmeticTypedModelSyntax.ready G (worker_limit P) R V T A (and_left _ _ _ HP)). Defined.
Definition construct G P : derives G (package P).
Proof.
 unfold package;eapply ArithmeticBoundedBlockMapping.map_block;
 [|exact (ArithmeticTypedModels.construct G (worker_limit P))].
 apply and_intro;[apply here|apply covers].
Defined.
Definition limit B W:=Add (ArithmeticIteratedEnvironmentBounds.completion_limit B W)
 (Add (ArithmeticIteratedEnvironmentBounds.target_limit B W) (ArithmeticIteratedEnvironmentBounds.append_limit B W)).
Definition budget B W:=Add (ArithmeticFiniteSetActions.capacity (Succ (ArithmeticIteratedEnvironmentBounds.target_limit B W)))
 (Add (ArithmeticTypedModelSyntax.model_limit (limit B W)) (ArithmeticTypedModelSyntax.storage (limit B W))).
Lemma limit_subst B W f : subst_term f (limit B W)=limit (subst_term f B) (subst_term f W).
Proof. unfold limit;cbn [subst_term];rewrite ArithmeticIteratedEnvironmentBounds.completion_limit_subst,
 ArithmeticIteratedEnvironmentBounds.target_limit_subst,ArithmeticIteratedEnvironmentBounds.append_limit_subst;reflexivity. Qed.
Lemma budget_subst B W f : subst_term f (budget B W)=budget (subst_term f B) (subst_term f W).
Proof. unfold budget,ArithmeticFiniteSetActions.capacity;cbn [subst_term];rewrite ArithmeticIteratedEnvironmentBounds.target_limit_subst,
 ArithmeticTypedModelSyntax.model_limit_subst,ArithmeticTypedModelSyntax.storage_subst,limit_subst;reflexivity. Qed.
Definition original_storage G B W : derives G (Le
 (ArithmeticFiniteSetActions.capacity (Succ (ArithmeticIteratedEnvironmentBounds.target_limit B W))) (budget B W)).
Proof. apply extend_right. Defined.
Definition normal_storage G B W : derives G (Le (ArithmeticTypedModelSyntax.storage (limit B W)) (budget B W)).
Proof. eapply transitive;apply extend_left. Defined.
Definition model_bounds G B W : derives G (Le (ArithmeticTypedModelSyntax.model_limit (limit B W)) (budget B W)).
Proof. eapply transitive;[apply extend_right|apply extend_left]. Defined.
Definition fixed_height:=ArithmeticTermTowerBounds.height (budget (Var 0) (Var 1)).
Definition tower_bound G B W X (HB:derives G (Le B X)) (HW:derives G (Le W X)) :
 derives G (Le (budget B W) (ArithmeticTermTowerBounds.iterate fixed_height X)).
Proof.
 pose (sigma:=fun i=>match i with 0=>B|_=>W end).
 assert (HX:forall i,derives G (Le (sigma i) X)) by (intros [|i];assumption).
 pose proof (ArithmeticTermTowerBounds.expression_bound (budget (Var 0) (Var 1)) G sigma X HX) as H.
 rewrite budget_subst in H;exact H.
Defined.
End ArithmeticIteratedNormalModels.
Print Assumptions ArithmeticIteratedNormalModels.construct.
Print Assumptions ArithmeticIteratedNormalModels.tower_bound.
