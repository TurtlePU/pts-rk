(** Associativity of addition in the original EA deduction calculus. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
  ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions.
Module ArithmeticAdditionAssociativity.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
  ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Definition associative_all s t : derives [] (All (Eq
  (Add (Add (shift_term s) (shift_term t)) (Var 0))
  (Add (shift_term s) (Add (shift_term t) (Var 0))))).
Proof.
  apply induct;[constructor| |].
  - cbn [inst subst_formula subst_term];rewrite !instantiate_shift_term.
    eapply ArithmeticEquality.transitivity;[apply arithmetic,addition_zero|].
    apply symmetry,addition_right;apply arithmetic,addition_zero.
  - apply all_intro,imp_intro;cbn [subst_formula subst_term next_subst];rewrite !next_shift.
    eapply ArithmeticEquality.transitivity;[apply arithmetic,addition_successor|].
    eapply ArithmeticEquality.transitivity;[apply successor,here|].
    apply symmetry;eapply ArithmeticEquality.transitivity.
    + apply addition_right;apply arithmetic,addition_successor.
    + apply arithmetic,addition_successor.
Defined.
Definition associative G s t u : derives G (Eq (Add (Add s t) u) (Add s (Add t u))).
Proof.
  pose proof (all_elim G _ u (closed G _ (associative_all s t))) as K.
  cbn [inst subst_formula subst_term replace_zero] in K;rewrite !instantiate_shift_term in K;exact K.
Defined.
End ArithmeticAdditionAssociativity.
Print Assumptions ArithmeticAdditionAssociativity.associative.
