(** Additive cancellation and nonnegative extension as actual EA deductions. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
  ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionOrder.
Module ArithmeticAdditionCancellation.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
  ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticAdditionOrder.ArithmeticAdditionOrder.
Definition cancel_all s t : derives [] (All (Imp
  (Eq (Add (shift_term s) (Var 0)) (Add (shift_term t) (Var 0)))
  (Eq (shift_term s) (shift_term t)))).
Proof.
  apply induct;[repeat constructor| |].
  - cbn [inst subst_formula subst_term];rewrite !instantiate_shift_term;apply imp_intro.
    eapply ArithmeticEquality.transitivity;[apply symmetry;apply arithmetic,addition_zero|].
    eapply ArithmeticEquality.transitivity;[apply here|apply arithmetic,addition_zero].
  - apply all_intro,imp_intro;cbn [subst_formula subst_term next_subst];rewrite !next_shift.
    apply imp_intro;eapply imp_elim;[apply under,here|].
    eapply imp_elim;[apply arithmetic,successor_injective|].
    eapply ArithmeticEquality.transitivity;[apply symmetry;apply arithmetic,addition_successor|].
    eapply ArithmeticEquality.transitivity;[apply here|apply arithmetic,addition_successor].
Defined.
Definition cancel_right G s t u (H:derives G (Eq (Add s u) (Add t u))) : derives G (Eq s t).
Proof.
  pose proof (all_elim G _ u (closed G _ (cancel_all s t))) as K.
  cbn [inst subst_formula subst_term replace_zero] in K;rewrite !instantiate_shift_term in K.
  exact (imp_elim _ _ _ K H).
Defined.
Definition cancel_left G s t u (H:derives G (Eq (Add u s) (Add u t))) : derives G (Eq s t).
Proof.
  apply (cancel_right G s t u).
  eapply ArithmeticEquality.transitivity;[apply commutative|].
  eapply ArithmeticEquality.transitivity;[exact H|apply commutative].
Defined.
Definition extend_right G s t : derives G (Le s (Add s t)).
Proof.
  eapply left_equality;[apply arithmetic,addition_zero|].
  apply right_monotone,zero.
Defined.
End ArithmeticAdditionCancellation.
Print Assumptions ArithmeticAdditionCancellation.cancel_left.
Print Assumptions ArithmeticAdditionCancellation.extend_right.
