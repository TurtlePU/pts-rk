(** A bounded difference witness for the primitive order relation. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
  ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions
  ArithmeticDigitSubstitution ArithmeticFormulaActions.
Module ArithmeticOrderDifference.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
  ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution
  ArithmeticFormulaActions.ArithmeticFormulaActions.
Definition difference s t := BEx t (Eq (shift_term t) (Add (shift_term s) (Var 0))).
Lemma difference_subst f s t : subst_formula f (difference s t)=difference (subst_term f s) (subst_term f t).
Proof. unfold difference,BEx;cbn [subst_formula subst_term lift_subst];rewrite !lift_shift;reflexivity. Qed.
Lemma difference_rename f s t : rename_formula f (difference s t)=difference (rename_term f s) (rename_term f t).
Proof. unfold difference,BEx;cbn [rename_formula rename_term lift_rename];rewrite !rename_shift;reflexivity. Qed.
Definition introduce G s t d (HB:derives G (Le d t)) (HE:derives G (Eq t (Add s d))) :
  derives G (difference s t).
Proof.
  apply (ex_intro _ _ d);cbn [inst subst_formula subst_term replace_zero];rewrite !instantiate_shift_term.
  apply and_intro;assumption.
Defined.
Definition total_all s : derives [] (All (Imp (Le (shift_term s) (Var 0))
  (difference (shift_term s) (Var 0)))).
Proof.
  apply induct;[unfold difference;repeat constructor| |].
  - cbn [inst subst_formula subst_term];rewrite difference_subst,!instantiate_shift_term;apply imp_intro.
    apply (introduce _ _ _ Zero);[apply zero|].
    eapply ArithmeticEquality.transitivity;[apply symmetry;eapply forward;[apply arithmetic,order_zero|apply here]|].
    apply symmetry;apply arithmetic,addition_zero.
  - apply all_intro,imp_intro;cbn [subst_formula subst_term next_subst];rewrite difference_subst,!next_shift.
    apply imp_intro;eapply or_elim;[eapply forward;[apply arithmetic,order_successor|apply here]| |].
    + eapply ex_elim;[eapply imp_elim;[apply under,under,here|apply here]|].
      unfold shift_formula;rewrite difference_rename;cbn [rename_term].
      apply (introduce _ _ _ (Succ (Var 0))).
      * apply successor_monotone;eapply and_left;apply here.
      * eapply ArithmeticEquality.transitivity;[apply successor;eapply and_right;apply here|].
        apply symmetry;apply arithmetic,addition_successor.
    + apply (introduce _ _ _ Zero);[apply zero|].
      eapply ArithmeticEquality.transitivity;[apply symmetry,here|].
      apply symmetry;apply arithmetic,addition_zero.
Defined.
Definition total G s t (H:derives G (Le s t)) : derives G (difference s t).
Proof.
  pose proof (all_elim G _ t (closed G _ (total_all s))) as D.
  cbn [inst subst_formula subst_term replace_zero] in D;rewrite difference_subst,!instantiate_shift_term in D.
  exact (imp_elim _ _ _ D H).
Defined.
End ArithmeticOrderDifference.
Print Assumptions ArithmeticOrderDifference.total.
