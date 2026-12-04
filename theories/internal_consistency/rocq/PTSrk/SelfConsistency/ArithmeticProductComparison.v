(** Monotonicity in the first factor and a strict square-gap deduction. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
  ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
  ArithmeticAdditionOrder ArithmeticMultiplicationOrder.
Module ArithmeticProductComparison.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
  ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Definition monotone_all s t : derives [] (All (Imp (Le (shift_term s) (shift_term t))
  (Le (Mul (shift_term s) (Var 0)) (Mul (shift_term t) (Var 0))))).
Proof.
  apply induct;[repeat constructor| |].
  - cbn [inst subst_formula subst_term];rewrite !instantiate_shift_term;apply imp_intro.
    eapply left_equality;[apply symmetry;apply arithmetic,multiplication_zero|apply zero].
  - apply all_intro,imp_intro;cbn [subst_formula subst_term next_subst];rewrite !next_shift.
    apply imp_intro;eapply left_equality;[apply symmetry;apply arithmetic,multiplication_successor|].
    eapply right_equality;[apply symmetry;apply arithmetic,multiplication_successor|].
    apply ArithmeticAdditionOrder.monotone;
      [eapply imp_elim;[apply under,here|apply here]|apply here].
Defined.
Definition left_monotone G s t u (H:derives G (Le s t)) : derives G (Le (Mul s u) (Mul t u)).
Proof.
  pose proof (all_elim G _ u (closed G _ (monotone_all s t))) as K.
  cbn [inst subst_formula subst_term replace_zero] in K;rewrite !instantiate_shift_term in K.
  exact (imp_elim _ _ _ K H).
Defined.
Definition monotone G s t u v (H:derives G (Le s t)) (K:derives G (Le u v)) :
  derives G (Le (Mul s u) (Mul t v)).
Proof. eapply transitive;[apply left_monotone;exact H|apply ArithmeticMultiplicationOrder.right_monotone;exact K]. Defined.
Definition square_gap G s t (H:derives G (Le (Succ s) t)) :
  derives G (Le (Succ (Add (Mul s s) s)) (Mul t t)).
Proof.
  eapply transitive with (t:=Mul (Succ s) (Succ s)).
  - eapply left_equality;[apply arithmetic,addition_successor|].
    eapply right_equality;[apply symmetry;apply arithmetic,multiplication_successor|].
    apply ArithmeticAdditionOrder.left_monotone,left_monotone,successor_right,reflexive.
  - apply monotone;exact H.
Defined.
End ArithmeticProductComparison.
Print Assumptions ArithmeticProductComparison.monotone.
Print Assumptions ArithmeticProductComparison.square_gap.
