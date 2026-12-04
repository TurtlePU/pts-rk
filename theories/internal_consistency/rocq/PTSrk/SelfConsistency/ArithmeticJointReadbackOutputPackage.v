(** A common existential package for constructed fixed models and a
    mass-bounded readback. The same package serves application and replacement. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions
 ArithmeticDigitSubstitution ArithmeticClauseFormula ArithmeticClauseRenaming
 ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks ArithmeticWitnessAssignments ArithmeticBoundedClauseSyntax
 ArithmeticWorkerWorkBounds ArithmeticJointReadbackModelSyntax
 ArithmeticJointReadbackInitialResources ArithmeticJointReadbackInitialSetup
 ArithmeticJointReadbackInitialApplication.
Module ArithmeticJointReadbackOutputPackage.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
 ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax
 ArithmeticWitnessAssignments.ArithmeticWitnessAssignments
 ArithmeticJointReadbackInitialResources.ArithmeticJointReadbackInitialResources
 ArithmeticJointReadbackInitialSetup.ArithmeticJointReadbackInitialSetup.
Definition storage B V M Q:=ArithmeticJointReadbackModelSyntax.storage
 B V M (ArithmeticWorkerWorkBounds.limit M)
 (mass_budget Q (ArithmeticWorkerWorkBounds.maximum M))
 (context_budget M Q (ArithmeticWorkerWorkBounds.maximum M))
 (count_budget M Q (ArithmeticWorkerWorkBounds.maximum M))
 (code_budget M Q (ArithmeticWorkerWorkBounds.maximum M)).
Definition point B V M Q n t v R H T S J Z O N L:=And
 (models B V M Q R H T S J Z O N L)
 (ArithmeticJointReadbackInitialApplication.output B V M Q H R T S J Z O N L n t v).
Definition package B V M Q n t v:=exists_block 9 (storage B V M Q)
 (point (up 9 B) (up 9 V) (up 9 M) (up 9 Q) (up 9 n) (up 9 t) (up 9 v)
 (Var 8) (Var 7) (Var 6) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)).
Lemma storage_rename B V M Q rho : rename_term rho (storage B V M Q)=storage (rename_term rho B) (rename_term rho V) (rename_term rho M) (rename_term rho Q).
Proof. unfold storage;rewrite ArithmeticJointReadbackModelSyntax.storage_rename,!mass_budget_rename,!context_budget_rename,!count_budget_rename,!code_budget_rename,!ArithmeticWorkerWorkBounds.maximum_rename,!ArithmeticWorkerWorkBounds.limit_rename;reflexivity. Qed.
Lemma storage_subst B V M Q rho : subst_term rho (storage B V M Q)=storage (subst_term rho B) (subst_term rho V) (subst_term rho M) (subst_term rho Q).
Proof. unfold storage;rewrite ArithmeticJointReadbackModelSyntax.storage_subst,!mass_budget_subst,!context_budget_subst,!count_budget_subst,!code_budget_subst,!ArithmeticWorkerWorkBounds.maximum_subst,!ArithmeticWorkerWorkBounds.limit_subst;reflexivity. Qed.
Lemma point_rename B V M Q n t v R H T S J Z O N L rho : rename_formula rho (point B V M Q n t v R H T S J Z O N L)=point (rename_term rho B) (rename_term rho V) (rename_term rho M) (rename_term rho Q) (rename_term rho n) (rename_term rho t) (rename_term rho v) (rename_term rho R) (rename_term rho H) (rename_term rho T) (rename_term rho S) (rename_term rho J) (rename_term rho Z) (rename_term rho O) (rename_term rho N) (rename_term rho L).
Proof. unfold point;cbn [rename_formula];rewrite models_rename,ArithmeticJointReadbackInitialApplication.output_rename;reflexivity. Qed.
Lemma point_subst B V M Q n t v R H T S J Z O N L rho : subst_formula rho (point B V M Q n t v R H T S J Z O N L)=point (subst_term rho B) (subst_term rho V) (subst_term rho M) (subst_term rho Q) (subst_term rho n) (subst_term rho t) (subst_term rho v) (subst_term rho R) (subst_term rho H) (subst_term rho T) (subst_term rho S) (subst_term rho J) (subst_term rho Z) (subst_term rho O) (subst_term rho N) (subst_term rho L).
Proof. unfold point;cbn [subst_formula];rewrite models_subst,ArithmeticJointReadbackInitialApplication.output_subst;reflexivity. Qed.
Lemma package_rename B V M Q n t v rho : rename_formula rho (package B V M Q n t v)=package (rename_term rho B) (rename_term rho V) (rename_term rho M) (rename_term rho Q) (rename_term rho n) (rename_term rho t) (rename_term rho v).
Proof. unfold package;rewrite block_rename,storage_rename,point_rename,!up_rename;reflexivity. Qed.
Definition introduce G B V M Q n t v R H T S J Z O N L
 (HB:forall i,i<9->derives G (Le (nth i [L;N;O;Z;J;S;T;H;R] Zero) (storage B V M Q)))
 (HM:derives G (models B V M Q R H T S J Z O N L))
 (HO:derives G (ArithmeticJointReadbackInitialApplication.output B V M Q H R T S J Z O N L n t v)) :
 derives G (package B V M Q n t v).
Proof.
 unfold package;eapply (witnesses _ 9 _ _ (fun i=>nth i [L;N;O;Z;J;S;T;H;R] Zero));[exact HB|].
 rewrite point_subst,!assign_up;cbn [subst_term assign nth];apply and_intro;assumption.
Defined.
Definition model_package B V M Q:=exists_block 9 (storage B V M Q)
 (models (up 9 B) (up 9 V) (up 9 M) (up 9 Q)
 (Var 8) (Var 7) (Var 6) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)).
Lemma model_package_exact B V M Q : model_package B V M Q=ArithmeticJointReadbackInitialSetup.package B V M Q.
Proof.
 unfold model_package,ArithmeticJointReadbackInitialSetup.package,
 ArithmeticJointReadbackModelSyntax.package,storage,models,up.
 rewrite !mass_budget_rename,!context_budget_rename,!count_budget_rename,!code_budget_rename,
 !ArithmeticWorkerWorkBounds.maximum_rename,!ArithmeticWorkerWorkBounds.limit_rename.
 reflexivity.
Qed.
Definition construct_models G B V M Q : derives G (model_package B V M Q).
Proof. rewrite model_package_exact;apply ArithmeticJointReadbackInitialSetup.construct. Defined.
End ArithmeticJointReadbackOutputPackage.
Print Assumptions ArithmeticJointReadbackOutputPackage.introduce.
Print Assumptions ArithmeticJointReadbackOutputPackage.construct_models.
