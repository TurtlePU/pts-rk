(** Construct a finite mass graph covering every numeric input below B. The
    graph's general envelope law is derived, not included as an assumption. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions
 ArithmeticDomainDeductions ArithmeticFormulaActions ArithmeticFiniteSetActions ArithmeticCallSyntax ArithmeticDigitSubstitution
 ArithmeticCertificateMassProgram ArithmeticCertificateMassViews ArithmeticCertificateMassSyntax ArithmeticCertificateMassBound.
Module ArithmeticConstructedCertificateMass.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions
 ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticFiniteSetActions.ArithmeticFiniteSetActions ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticDigitSubstitution.ArithmeticDigitSubstitution
 ArithmeticCertificateMassProgram.ArithmeticCertificateMassProgram.

Definition limit B:=query B (Succ B).
Definition cap B:=capacity (Succ (limit B)).
Lemma limit_rename B f : rename_term f (limit B)=limit (rename_term f B).
Proof. unfold limit,query;rewrite invoke_rename;reflexivity. Qed.
Lemma limit_subst B f : subst_term f (limit B)=limit (subst_term f B).
Proof. unfold limit,query;rewrite invoke_subst;reflexivity. Qed.
Lemma cap_rename B f : rename_term f (cap B)=cap (rename_term f B).
Proof. unfold cap,capacity;cbn [rename_term];rewrite limit_rename;reflexivity. Qed.
Definition initial G B H c (HM:derives G (model (limit B) H)) (HC:derives G (Le c B)) :
 derives G (fact (limit B) H c (Succ c)).
Proof.
 apply opaque;[exact HM|];apply ArithmeticCertificateMassViews.query_monotone;
 [exact HC|apply successor_monotone;exact HC].
Defined.
Definition input_law B H:=All (Imp (Le (Var 0) (shift_term B))
 (fact (limit (shift_term B)) (shift_term H) (Var 0) (Succ (Var 0)))).
Definition envelope_law B H:=All (ArithmeticCertificateMassSyntax.property (limit B) H).
Definition point B H:=And (model (limit B) H) (And (input_law B H) (envelope_law B H)).
Lemma input_law_rename B H f : rename_formula f (input_law B H)=input_law (rename_term f B) (rename_term f H).
Proof. unfold input_law;cbn [rename_formula];rewrite fact_rename,limit_rename;cbn [rename_term lift_rename];rewrite !rename_shift;reflexivity. Qed.
Lemma input_law_subst B H f : subst_formula f (input_law B H)=input_law (subst_term f B) (subst_term f H).
Proof. unfold input_law;cbn [subst_formula];rewrite fact_subst,limit_subst;cbn [subst_term lift_subst];rewrite !lift_shift;reflexivity. Qed.
Lemma point_rename B H f : rename_formula f (point B H)=point (rename_term f B) (rename_term f H).
Proof. unfold point,envelope_law;cbn [rename_formula];rewrite model_rename,input_law_rename,ArithmeticCertificateMassSyntax.property_rename,limit_rename;reflexivity. Qed.
Lemma point_subst B H f : subst_formula f (point B H)=point (subst_term f B) (subst_term f H).
Proof.
 unfold point,envelope_law;cbn [subst_formula];rewrite model_subst,input_law_subst,limit_subst.
 unfold ArithmeticCertificateMassSyntax.property;rewrite ArithmeticCertificateMassSyntax.at_subst,!lift_shift;reflexivity.
Qed.
Definition package B:=BEx (cap B) (point (shift_term B) (Var 0)).
Lemma package_rename B f : rename_formula f (package B)=package (rename_term f B).
Proof. unfold package,BEx;cbn [rename_formula];rewrite point_rename;cbn [rename_term lift_rename];rewrite !rename_shift;reflexivity. Qed.
Definition laws G B H (HM:derives G (model (limit B) H)) : derives G (point B H).
Proof.
 apply and_intro;[exact HM|apply and_intro].
 - pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite model_rename,limit_rename in PM.
   apply all_intro,imp_intro;apply initial;[apply under;exact PM|apply here].
 - apply ArithmeticCertificateMassBound.all_envelopes;exact HM.
Defined.
Definition introduce G B H (BH:derives G (Le H (cap B)))
 (HM:derives G (model (limit B) H)) : derives G (package B).
Proof.
 apply (ex_intro _ _ H);unfold inst;cbn [subst_formula];rewrite point_subst,!instantiate_shift_term;
 cbn [subst_term replace_zero];apply and_intro;[exact BH|apply laws;exact HM].
Defined.
Definition construct G B : derives G (package B).
Proof.
 pose proof (exists_model G (limit B)) as EX.
 unfold BEx,shift_term in EX;cbn [rename_term] in EX;rewrite !limit_rename in EX.
 eapply ex_elim;[exact EX|];unfold shift_formula;rewrite package_rename.
 eapply introduce;[eapply and_left;apply here|eapply and_right;apply here].
Defined.
Definition universal : derives [] (All (package (Var 0))).
Proof. apply all_intro,construct. Defined.
End ArithmeticConstructedCertificateMass.
