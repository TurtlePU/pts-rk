(** Syntactic substitution composition for parameterized arithmetic matrices. *)
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ArithmeticEquality
  ArithmeticFormulaSubstitution ArithmeticDigitSubstitution ArithmeticFormulaActions.
Module ArithmeticSubstitutionComposition.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ArithmeticEquality.ArithmeticEquality
  ArithmeticFormulaSubstitution.ArithmeticFormulaSubstitution ArithmeticDigitSubstitution.ArithmeticDigitSubstitution
  ArithmeticFormulaActions.ArithmeticFormulaActions.
Lemma term_variables t f : subst_term (fun i=>Var (f i)) t=rename_term f t.
Proof. induction t;cbn [subst_term rename_term];congruence. Qed.
Lemma term_comp t : forall f g,subst_term f (subst_term g t)=subst_term (fun i=>subst_term f (g i)) t.
Proof. induction t;intros;cbn [subst_term];f_equal;auto. Qed.
Lemma formula_comp A : forall f g,subst_formula f (subst_formula g A)=
  subst_formula (fun i=>subst_term f (g i)) A.
Proof.
  induction A;intros;cbn [subst_formula];rewrite ?term_comp,?IHA1,?IHA2;try reflexivity;
    f_equal;rewrite IHA;apply subst_formula_ext;intros [|i];cbn [lift_subst subst_term];
    try reflexivity;apply lift_shift.
Qed.
End ArithmeticSubstitutionComposition.
Print Assumptions ArithmeticSubstitutionComposition.formula_comp.
