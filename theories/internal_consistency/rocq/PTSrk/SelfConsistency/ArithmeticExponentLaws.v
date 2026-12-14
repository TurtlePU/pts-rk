(** Elementary identities and order bounds for the original exponential.
    These are EA deductions, for use in bounded table construction. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
  ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions
  ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticMultiplicationLaws ArithmeticDigitBounds.
Module ArithmeticExponentLaws.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
  ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions.
Definition addition_one G t : derives G (Eq (Add t (Succ Zero)) (Succ t)).
Proof.
  eapply ArithmeticEquality.transitivity;[apply arithmetic,addition_successor|].
  apply successor;apply arithmetic,addition_zero.
Defined.
Definition sum_all s : derives [] (All (Eq (Exp (Add (shift_term s) (Var 0)))
  (Mul (Exp (shift_term s)) (Exp (Var 0))))).
Proof.
  apply induct;[constructor| |].
  - cbn [inst subst_formula subst_term];rewrite !instantiate_shift_term.
    eapply ArithmeticEquality.transitivity;[apply exponential;apply arithmetic,addition_zero|].
    apply symmetry;eapply ArithmeticEquality.transitivity;[apply multiplication_right;apply arithmetic,exponent_zero|].
    apply ArithmeticMultiplicationLaws.one_right.
  - apply all_intro,imp_intro;cbn [subst_formula subst_term next_subst];rewrite !next_shift.
    eapply ArithmeticEquality.transitivity;[apply exponential;apply arithmetic,addition_successor|].
    eapply ArithmeticEquality.transitivity;[apply arithmetic,exponent_successor|].
    eapply ArithmeticEquality.transitivity;[apply addition;apply here|].
    apply symmetry;eapply ArithmeticEquality.transitivity;[apply multiplication_right;apply arithmetic,exponent_successor|].
    apply ArithmeticMultiplicationLaws.distribute_right.
Defined.
Definition sum G s t : derives G (Eq (Exp (Add s t)) (Mul (Exp s) (Exp t))).
Proof.
  pose proof (all_elim G _ t (closed G _ (sum_all s))) as D.
  cbn [inst subst_formula subst_term replace_zero] in D;rewrite !instantiate_shift_term in D;exact D.
Defined.
Definition step G t : derives G (Le (Exp t) (Exp (Succ t))).
Proof.
  eapply right_equality;[apply symmetry;apply arithmetic,exponent_successor|].
  apply ArithmeticAdditionCancellation.extend_right.
Defined.
Definition lower_all : derives [] (All (Le (Succ (Var 0)) (Exp (Var 0)))).
Proof.
  apply induct;[constructor| |].
  - eapply right_equality;[apply symmetry;apply arithmetic,exponent_zero|apply reflexive].
  - apply all_intro,imp_intro.
    eapply left_equality;[apply addition_one|].
    eapply right_equality;[apply symmetry;apply arithmetic,exponent_successor|].
    apply ArithmeticAdditionOrder.monotone;[apply here|apply ArithmeticDigitBounds.positive].
Defined.
Definition lower G t : derives G (Le (Succ t) (Exp t)).
Proof. exact (all_elim G _ t (closed G _ lower_all)). Defined.
Definition monotone_all s : derives [] (All (Imp (Le (shift_term s) (Var 0))
  (Le (Exp (shift_term s)) (Exp (Var 0))))).
Proof.
  apply induct;[repeat constructor| |].
  - cbn [inst subst_formula subst_term];rewrite !instantiate_shift_term;apply imp_intro.
    eapply left_equality;[apply symmetry,exponential;eapply forward;[apply arithmetic,order_zero|apply here]|].
    apply reflexive.
  - apply all_intro,imp_intro;cbn [subst_formula subst_term next_subst];rewrite !next_shift.
    apply imp_intro;eapply or_elim;[eapply forward;[apply arithmetic,order_successor|apply here]| |].
    + eapply ArithmeticOrderDeductions.transitive;[eapply imp_elim;[apply under,under,here|apply here]|apply step].
    + eapply left_equality;[apply symmetry,exponential,here|apply reflexive].
Defined.
Definition monotone G s t (H:derives G (Le s t)) : derives G (Le (Exp s) (Exp t)).
Proof.
  pose proof (all_elim G _ t (closed G _ (monotone_all s))) as D.
  cbn [inst subst_formula subst_term replace_zero] in D;rewrite !instantiate_shift_term in D.
  exact (imp_elim _ _ _ D H).
Defined.
End ArithmeticExponentLaws.
Print Assumptions ArithmeticExponentLaws.sum.
Print Assumptions ArithmeticExponentLaws.lower.
Print Assumptions ArithmeticExponentLaws.monotone.
