(** Construct the counted graph and derive its complete source-worker coverage
    law in EA. The source model is supplied; neither counts nor readbacks are. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticFormulaActions ArithmeticDigitSubstitution
 ArithmeticFiniteSetActions ArithmeticHereditaryFacts ArithmeticWorkerWorkFacts ArithmeticWorkerWorkBounds
 ArithmeticWorkerWorkSyntax ArithmeticWorkerWorkCoverage.
Module ArithmeticConstructedWorkerWork.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFiniteSetActions.ArithmeticFiniteSetActions
 ArithmeticWorkerWorkFacts.ArithmeticWorkerWorkFacts ArithmeticWorkerWorkBounds.ArithmeticWorkerWorkBounds
 ArithmeticWorkerWorkSyntax.ArithmeticWorkerWorkSyntax ArithmeticWorkerWorkCoverage.ArithmeticWorkerWorkCoverage.

Definition cap V:=capacity (Succ (limit V)).
Definition point V R T:=And (model (limit V) R (Succ V) T (Succ (limit V)))
 (All (property V R (limit V) T)).
Lemma cap_rename V f : rename_term f (cap V)=cap (rename_term f V).
Proof. unfold cap,capacity;cbn [rename_term];rewrite limit_rename;reflexivity. Qed.
Lemma point_rename V R T f : rename_formula f (point V R T)=point (rename_term f V) (rename_term f R) (rename_term f T).
Proof. unfold point;cbn [rename_formula];rewrite model_rename,property_rename,!limit_rename;reflexivity. Qed.
Lemma point_subst V R T f : subst_formula f (point V R T)=point (subst_term f V) (subst_term f R) (subst_term f T).
Proof. unfold point;cbn [subst_formula];rewrite model_subst,limit_subst.
 unfold property;rewrite joint_subst,!lift_shift;reflexivity. Qed.
Definition package V R:=BEx (cap V) (point (shift_term V) (shift_term R) (Var 0)).
Lemma package_rename V R f : rename_formula f (package V R)=package (rename_term f V) (rename_term f R).
Proof. unfold package,BEx;cbn [rename_formula];rewrite point_rename;cbn [rename_term lift_rename];rewrite !rename_shift;reflexivity. Qed.
Definition introduce G V Source d R T (HT:derives G (Le T (cap V)))
 (HS:derives G (ArithmeticHereditaryFacts.model V Source d R (Succ V)))
 (HM:derives G (model (limit V) R (Succ V) T (Succ (limit V)))) : derives G (package V R).
Proof.
 apply (ex_intro _ _ T);unfold inst;cbn [subst_formula];rewrite point_subst,!instantiate_shift_term;
 cbn [subst_term replace_zero];apply and_intro;[exact HT|apply and_intro;[exact HM|eapply all_counts;[exact HS|exact HM]]].
Defined.
Definition construct G V Source d R (HS:derives G (ArithmeticHereditaryFacts.model V Source d R (Succ V))) :
 derives G (package V R).
Proof.
 pose proof (renaming _ _ Datatypes.S HS) as PS;rewrite ArithmeticHereditaryFacts.model_rename in PS.
 pose proof (exists_model G (limit V) R (Succ V) (Succ (limit V))) as EX.
 unfold BEx,shift_term in EX;cbn [rename_term] in EX;rewrite !limit_rename in EX.
 eapply ex_elim;[exact EX|];unfold shift_formula;rewrite package_rename.
 eapply introduce;[eapply and_left;apply here|relax PS|eapply and_right;apply here].
Defined.
Definition universal : derives [] (All (All (All (All
 (Imp (ArithmeticHereditaryFacts.model (Var 3) (Var 2) (Var 1) (Var 0) (Succ (Var 3)))
 (package (Var 3) (Var 0))))))).
Proof. do 4 apply all_intro;apply imp_intro;eapply construct;apply here. Defined.
End ArithmeticConstructedWorkerWork.
