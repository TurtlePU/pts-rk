(** Internal bounds for the witnesses of a digit certificate. The exponential
    divisor is positive by EA induction; every supplied quotient/remainder is
    consequently bounded by the table number itself. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
  ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions
  ArithmeticAdditionOrder ArithmeticAdditionCancellation.
Module ArithmeticDigitBounds.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
  ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticAdditionCancellation.ArithmeticAdditionCancellation.
Definition one:=Succ Zero.
Definition extend_left G s t : derives G (Le t (Add s t)).
Proof. eapply right_equality;[apply ArithmeticAdditionOrder.commutative|apply extend_right]. Defined.
Definition positive_all : derives [] (All (Le one (Exp (Var 0)))).
Proof.
  apply induct;[constructor| |].
  - eapply right_equality;[apply symmetry;apply arithmetic,exponent_zero|apply reflexive].
  - apply all_intro,imp_intro.
    eapply right_equality;[apply symmetry;apply arithmetic,exponent_successor|].
    eapply ArithmeticOrderDeductions.transitive;[apply here|apply extend_right].
Defined.
Definition positive G t : derives G (Le one (Exp t)).
Proof. exact (all_elim G _ t (closed G _ positive_all)). Defined.
Definition product_all a : derives [] (All (Imp (Le one (shift_term a))
  (Le (Var 0) (Mul (shift_term a) (Var 0))))).
Proof.
  apply induct;[repeat constructor| |].
  - cbn [inst subst_formula subst_term];rewrite !instantiate_shift_term;apply imp_intro,zero.
  - apply all_intro,imp_intro;cbn [subst_formula subst_term next_subst];rewrite !next_shift.
    apply imp_intro.
    eapply right_equality;[apply symmetry;apply arithmetic,multiplication_successor|].
    eapply left_equality.
    + eapply ArithmeticEquality.transitivity;[apply arithmetic,addition_successor|].
      apply successor;apply arithmetic,addition_zero.
    + apply ArithmeticAdditionOrder.monotone;
        [eapply imp_elim;[apply under,here|apply here]|apply here].
Defined.
Definition product_lower G a q (H:derives G (Le one a)) : derives G (Le q (Mul a q)).
Proof.
  pose proof (all_elim G _ q (closed G _ (product_all a))) as K.
  cbn [inst subst_formula subst_term replace_zero] in K;rewrite !instantiate_shift_term in K.
  exact (imp_elim _ _ _ K H).
Defined.
Definition quotient_bound G T a q r (H:derives G (Le one a))
  (E:derives G (Eq T (Add (Mul a q) r))) : derives G (Le q T).
Proof.
  eapply right_equality;[apply symmetry;exact E|].
  eapply ArithmeticOrderDeductions.transitive;[apply product_lower;exact H|apply extend_right].
Defined.
Definition remainder_bound G T a q r (E:derives G (Eq T (Add (Mul a q) r))) : derives G (Le r T).
Proof. eapply right_equality;[apply symmetry;exact E|apply extend_left]. Defined.
End ArithmeticDigitBounds.
Print Assumptions ArithmeticDigitBounds.positive.
Print Assumptions ArithmeticDigitBounds.quotient_bound.
Print Assumptions ArithmeticDigitBounds.remainder_bound.
