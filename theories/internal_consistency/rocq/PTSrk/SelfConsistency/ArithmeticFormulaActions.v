(** Syntactic action laws used when an EA deduction introduces a fresh value.
    These proofs use pointwise substitution identities, not extensional axioms. *)
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ArithmeticEquality
  ArithmeticFormulaSubstitution ArithmeticDigitSubstitution ArithmeticInductionSyntax.
Module ArithmeticFormulaActions.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ArithmeticEquality.ArithmeticEquality
  ArithmeticFormulaSubstitution.ArithmeticFormulaSubstitution
  ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticInductionSyntax.ArithmeticInductionSyntax.
Lemma rename_shift t f : rename_term (lift_rename f) (shift_term t)=shift_term (rename_term f t).
Proof. unfold shift_term;rewrite !rename_term_comp;reflexivity. Qed.
Lemma rename_subst_formula A : forall f g,rename_formula f (subst_formula g A)=
  subst_formula (fun i=>rename_term f (g i)) A.
Proof.
  induction A;intros f g;cbn [rename_formula subst_formula];rewrite ?rename_subst_term,?IHA1,?IHA2;
    try reflexivity;f_equal;rewrite IHA;apply subst_formula_ext;intros [|i];
    cbn [lift_subst rename_term];try reflexivity;apply rename_shift.
Qed.
Lemma instantiate_shift A t : inst (shift_term t) (insert A)=shift_formula (inst t A).
Proof.
  unfold inst,insert,shift_formula;rewrite subst_rename_formula,rename_subst_formula.
  apply subst_formula_ext;intros [|i];reflexivity.
Qed.
End ArithmeticFormulaActions.
Print Assumptions ArithmeticFormulaActions.instantiate_shift.
