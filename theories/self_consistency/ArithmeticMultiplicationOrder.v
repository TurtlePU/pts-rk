(** Multiplication monotonicity as deduction data in the original EA calculus. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
  ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
  ArithmeticAdditionCancellation.
Module ArithmeticMultiplicationOrder.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
  ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticAdditionCancellation.ArithmeticAdditionCancellation.
Definition monotone_all a s : derives [] (All (Imp (Le (shift_term s) (Var 0))
  (Le (Mul (shift_term a) (shift_term s)) (Mul (shift_term a) (Var 0))))).
Proof.
  apply induct;[repeat constructor| |].
  - cbn [inst subst_formula subst_term];rewrite !instantiate_shift_term;apply imp_intro.
    eapply left_equality;[apply symmetry,multiplication_right;eapply forward;
      [apply arithmetic,order_zero|apply here]|apply reflexive].
  - apply all_intro,imp_intro;cbn [subst_formula subst_term next_subst];rewrite !next_shift.
    apply imp_intro;eapply or_elim;[eapply forward;[apply arithmetic,order_successor|apply here]| |].
    + eapply right_equality;[apply symmetry;apply arithmetic,multiplication_successor|].
      eapply ArithmeticOrderDeductions.transitive;
        [eapply imp_elim;[apply under,under,here|apply here]|apply extend_right].
    + eapply left_equality;[apply symmetry,multiplication_right,here|apply reflexive].
Defined.
Definition right_monotone G a s t (H:derives G (Le s t)) :
  derives G (Le (Mul a s) (Mul a t)).
Proof.
  pose proof (all_elim G _ t (closed G _ (monotone_all a s))) as K.
  cbn [inst subst_formula subst_term replace_zero] in K;rewrite !instantiate_shift_term in K.
  exact (imp_elim _ _ _ K H).
Defined.
End ArithmeticMultiplicationOrder.
Print Assumptions ArithmeticMultiplicationOrder.right_monotone.
