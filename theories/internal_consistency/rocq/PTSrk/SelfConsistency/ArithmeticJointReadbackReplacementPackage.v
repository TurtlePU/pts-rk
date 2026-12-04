(** A common existential package for constructed fixed models and a
    raw replacement, output Scope and mass-bounded readback. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions
 ArithmeticDigitSubstitution ArithmeticClauseFormula ArithmeticClauseRenaming
 ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks ArithmeticWitnessAssignments ArithmeticBoundedClauseSyntax
 ArithmeticWorkerWorkBounds ArithmeticJointReadbackModelSyntax
 ArithmeticJointReadbackInitialResources ArithmeticJointReadbackInitialSetup
 ArithmeticJointReadbackInitialApplication.
From PTSrk.SelfConsistency Require Import ArithmeticJointReadbackOutputPackage ArithmeticJointReadbackSetup ArithmeticJointReadbackData.
Module ArithmeticJointReadbackReplacementPackage.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
 ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax
 ArithmeticWitnessAssignments.ArithmeticWitnessAssignments
 ArithmeticJointReadbackSetup.ArithmeticJointReadbackSetup
 ArithmeticJointReadbackData.ArithmeticJointReadbackData
 ArithmeticJointReadbackInitialSetup.ArithmeticJointReadbackInitialSetup.
Definition value B V M Q H R T S J Z O N L n E t v x:=And
 (raw (parameters B V M Q H R T S J Z O N L) n E t x)
 (And (scope (parameters B V M Q H R T S J Z O N L) n x)
 (ArithmeticJointReadbackInitialApplication.output B V M Q H R T S J Z O N L n x v)).
Definition certificate B V M Q H R T S J Z O N L n E t v A:=BEx A
 (value (rename_term Datatypes.S B) (rename_term Datatypes.S V) (rename_term Datatypes.S M) (rename_term Datatypes.S Q) (rename_term Datatypes.S H) (rename_term Datatypes.S R) (rename_term Datatypes.S T) (rename_term Datatypes.S S) (rename_term Datatypes.S J) (rename_term Datatypes.S Z) (rename_term Datatypes.S O) (rename_term Datatypes.S N) (rename_term Datatypes.S L) (rename_term Datatypes.S n) (rename_term Datatypes.S E) (rename_term Datatypes.S t) (rename_term Datatypes.S v) (Var 0)).
Lemma value_rename B V M Q H R T S J Z O N L n E t v x rho : rename_formula rho (value B V M Q H R T S J Z O N L n E t v x)=value (rename_term rho B) (rename_term rho V) (rename_term rho M) (rename_term rho Q) (rename_term rho H) (rename_term rho R) (rename_term rho T) (rename_term rho S) (rename_term rho J) (rename_term rho Z) (rename_term rho O) (rename_term rho N) (rename_term rho L) (rename_term rho n) (rename_term rho E) (rename_term rho t) (rename_term rho v) (rename_term rho x).
Proof. unfold value;cbn [rename_formula];rewrite raw_rename,scope_rename,!parameters_rename,ArithmeticJointReadbackInitialApplication.output_rename;reflexivity. Qed.
Lemma value_subst B V M Q H R T S J Z O N L n E t v x rho : subst_formula rho (value B V M Q H R T S J Z O N L n E t v x)=value (subst_term rho B) (subst_term rho V) (subst_term rho M) (subst_term rho Q) (subst_term rho H) (subst_term rho R) (subst_term rho T) (subst_term rho S) (subst_term rho J) (subst_term rho Z) (subst_term rho O) (subst_term rho N) (subst_term rho L) (subst_term rho n) (subst_term rho E) (subst_term rho t) (subst_term rho v) (subst_term rho x).
Proof. unfold value;cbn [subst_formula];rewrite raw_subst,scope_subst,!parameters_subst,ArithmeticJointReadbackInitialApplication.output_subst;reflexivity. Qed.
Lemma certificate_rename B V M Q H R T S J Z O N L n E t v A rho : rename_formula rho (certificate B V M Q H R T S J Z O N L n E t v A)=certificate (rename_term rho B) (rename_term rho V) (rename_term rho M) (rename_term rho Q) (rename_term rho H) (rename_term rho R) (rename_term rho T) (rename_term rho S) (rename_term rho J) (rename_term rho Z) (rename_term rho O) (rename_term rho N) (rename_term rho L) (rename_term rho n) (rename_term rho E) (rename_term rho t) (rename_term rho v) (rename_term rho A).
Proof. unfold certificate,BEx;cbn [rename_formula];rewrite value_rename,!rename_shift;cbn [rename_term lift_rename];rewrite ?rename_shift;reflexivity. Qed.
Lemma certificate_subst B V M Q H R T S J Z O N L n E t v A rho : subst_formula rho (certificate B V M Q H R T S J Z O N L n E t v A)=certificate (subst_term rho B) (subst_term rho V) (subst_term rho M) (subst_term rho Q) (subst_term rho H) (subst_term rho R) (subst_term rho T) (subst_term rho S) (subst_term rho J) (subst_term rho Z) (subst_term rho O) (subst_term rho N) (subst_term rho L) (subst_term rho n) (subst_term rho E) (subst_term rho t) (subst_term rho v) (subst_term rho A).
Proof. unfold certificate,BEx;cbn [subst_formula];rewrite value_subst,!lift_shift;cbn [subst_term lift_subst];rewrite ?lift_shift;reflexivity. Qed.
Definition certificate_intro G B V M Q H R T S J Z O N L n E t v A x
 (BA:derives G (Le x A))
 (HV:derives G (value B V M Q H R T S J Z O N L n E t v x)) : derives G (certificate B V M Q H R T S J Z O N L n E t v A).
Proof. apply (ex_intro _ _ x);cbn [inst subst_formula subst_term replace_zero].
 rewrite value_subst,!instantiate_shift_term;cbn [subst_term replace_zero];apply and_intro;assumption. Defined.
Definition point B V M Q A n E t v R H T S J Z O N L:=And
 (models B V M Q R H T S J Z O N L)
 (certificate B V M Q H R T S J Z O N L n E t v A).
Definition package B V M Q A n E t v:=exists_block 9 (ArithmeticJointReadbackOutputPackage.storage B V M Q)
 (point (up 9 B) (up 9 V) (up 9 M) (up 9 Q) (up 9 A) (up 9 n) (up 9 E) (up 9 t) (up 9 v)
 (Var 8) (Var 7) (Var 6) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)).
Lemma point_rename B V M Q A n E t v R H T S J Z O N L rho : rename_formula rho (point B V M Q A n E t v R H T S J Z O N L)=point (rename_term rho B) (rename_term rho V) (rename_term rho M) (rename_term rho Q) (rename_term rho A) (rename_term rho n) (rename_term rho E) (rename_term rho t) (rename_term rho v) (rename_term rho R) (rename_term rho H) (rename_term rho T) (rename_term rho S) (rename_term rho J) (rename_term rho Z) (rename_term rho O) (rename_term rho N) (rename_term rho L).
Proof. unfold point;cbn [rename_formula];rewrite models_rename,certificate_rename;reflexivity. Qed.
Lemma point_subst B V M Q A n E t v R H T S J Z O N L rho : subst_formula rho (point B V M Q A n E t v R H T S J Z O N L)=point (subst_term rho B) (subst_term rho V) (subst_term rho M) (subst_term rho Q) (subst_term rho A) (subst_term rho n) (subst_term rho E) (subst_term rho t) (subst_term rho v) (subst_term rho R) (subst_term rho H) (subst_term rho T) (subst_term rho S) (subst_term rho J) (subst_term rho Z) (subst_term rho O) (subst_term rho N) (subst_term rho L).
Proof. unfold point;cbn [subst_formula];rewrite models_subst,certificate_subst;reflexivity. Qed.
Lemma package_rename B V M Q A n E t v rho : rename_formula rho (package B V M Q A n E t v)=package (rename_term rho B) (rename_term rho V) (rename_term rho M) (rename_term rho Q) (rename_term rho A) (rename_term rho n) (rename_term rho E) (rename_term rho t) (rename_term rho v).
Proof. unfold package;rewrite block_rename,ArithmeticJointReadbackOutputPackage.storage_rename,point_rename,!up_rename;reflexivity. Qed.
Definition introduce G B V M Q A n E t v R H T S J Z O N L
 (HB:forall i,i<9->derives G (Le (nth i [L;N;O;Z;J;S;T;H;R] Zero) (ArithmeticJointReadbackOutputPackage.storage B V M Q)))
 (HM:derives G (models B V M Q R H T S J Z O N L))
 (HC:derives G (certificate B V M Q H R T S J Z O N L n E t v A)) :
 derives G (package B V M Q A n E t v).
Proof. unfold package;eapply (witnesses _ 9 _ _ (fun i=>nth i [L;N;O;Z;J;S;T;H;R] Zero));[exact HB|].
 rewrite point_subst,!assign_up;cbn [subst_term assign nth];apply and_intro;assumption. Defined.
End ArithmeticJointReadbackReplacementPackage.
Print Assumptions ArithmeticJointReadbackReplacementPackage.introduce.
