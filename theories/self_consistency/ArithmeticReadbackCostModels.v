(** Construct both the finite measure table and the count of an actual
    accepted readback. No target table or successful count is assumed. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticDigitSubstitution
 ArithmeticFiniteSetActions ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticReadbackFunctionSyntax
 ArithmeticReadbackCostProgram ArithmeticReadbackCostOutput ArithmeticReadbackCostTotality.
Module ArithmeticReadbackCostModels.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution
 ArithmeticFiniteSetActions.ArithmeticFiniteSetActions ArithmeticReadbackCostProgram.ArithmeticReadbackCostProgram
 ArithmeticReadbackCostOutput.ArithmeticReadbackCostOutput.
Definition point B R m normal d U:=And (model (limit B) R m U)
 (measured (limit B) U normal d).
Definition package B R m normal d:=BEx (capacity (Succ (limit B)))
 (point (shift_term B) (shift_term R) (shift_term m) normal (shift_term d) (Var 0)).
Lemma point_bounded B R m normal d U : bounded (point B R m normal d U).
Proof. apply bounded_and;[apply model_bounded|apply measured_bounded]. Qed.
Lemma package_bounded B R m normal d : bounded (package B R m normal d).
Proof. apply bounded_ex,point_bounded. Qed.
Lemma point_rename B R m normal d U f : rename_formula f (point B R m normal d U)=
 point (rename_term f B) (rename_term f R) (rename_term f m) normal (rename_term f d) (rename_term f U).
Proof. unfold point;cbn [rename_formula];rewrite model_rename,measured_rename;cbn [rename_term];rewrite !limit_rename;reflexivity. Qed.
Lemma point_subst B R m normal d U f : subst_formula f (point B R m normal d U)=
 point (subst_term f B) (subst_term f R) (subst_term f m) normal (subst_term f d) (subst_term f U).
Proof. unfold point;cbn [subst_formula];rewrite model_subst,measured_subst;cbn [subst_term];rewrite !limit_subst;reflexivity. Qed.
Lemma package_rename B R m normal d f : rename_formula f (package B R m normal d)=
 package (rename_term f B) (rename_term f R) (rename_term f m) normal (rename_term f d).
Proof.
 unfold package,BEx,capacity;cbn [rename_formula rename_term];rewrite point_rename;
 cbn [rename_term lift_rename];rewrite !rename_shift;reflexivity.
Qed.
Definition introduce G B R m normal d U
 (HB:derives G (Le U (capacity (Succ (limit B)))))
 (HM:derives G (model (limit B) R m U))
 (HR:derives G (measured (limit B) U normal d)) : derives G (package B R m normal d).
Proof.
 apply (ex_intro _ _ U);cbn [inst subst_formula subst_term replace_zero];rewrite point_subst;
 cbn [subst_term replace_zero];rewrite !instantiate_shift_term.
 apply and_intro;[exact HB|apply and_intro;assumption].
Defined.
Definition construct G normal V R m T n t d v
 (MT:derives G (ArithmeticNormalizedFacts.model V R m T (Succ V)))
 (HF:derives G (ArithmeticNormalizedFacts.fact T (Succ V) (ArithmeticReadbackFunctionSyntax.op normal) [n;t;d;v])) :
 derives G (package V R m normal d).
Proof.
 pose proof (renaming _ _ S MT) as PT;rewrite ArithmeticNormalizedFacts.model_rename in PT.
 pose proof (renaming _ _ S HF) as PF;rewrite ArithmeticNormalizedFacts.fact_rename in PF;cbn [map rename_term] in PF.
 eapply ex_elim;[exact (ArithmeticReadbackCostProgram.exists_model G (limit V) R m)|].
 unfold shift_formula;rewrite package_rename.
 eapply introduce.
 - eapply and_left;apply here.
 - eapply and_right;apply here.
 - eapply ArithmeticReadbackCostTotality.readback_count;
   [apply under;exact PT|eapply and_right;apply here|apply reflexive|apply under;exact PF].
Defined.
End ArithmeticReadbackCostModels.
Print Assumptions ArithmeticReadbackCostModels.construct.
