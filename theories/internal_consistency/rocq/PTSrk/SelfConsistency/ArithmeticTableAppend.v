(** Append one base-2^b digit with an explicit bound and preservation of every
    earlier digit, all inside the original EA proof calculus. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
  ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions
  ArithmeticAdditionOrder ArithmeticMultiplicationOrder ArithmeticMultiplicationLaws ArithmeticExponentLaws
  ArithmeticOrderDifference ArithmeticDigitConstructors ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution
  ArithmeticDigitSubstitution.
Module ArithmeticTableAppend.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
  ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticBoundedDigits.ArithmeticBoundedDigits
  ArithmeticBoundedDigitSubstitution.ArithmeticBoundedDigitSubstitution ArithmeticDigitSubstitution.ArithmeticDigitSubstitution.
Definition append T b n x := Add T (Mul (Exp (Mul b n)) x).
Definition range G a b r x (HR:derives G (Le (Succ r) a)) (HX:derives G (Le (Succ x) b)) :
  derives G (Le (Succ (Add r (Mul a x))) (Mul a b)).
Proof.
  eapply left_equality;[apply left_successor|].
  eapply transitive;[apply ArithmeticAdditionOrder.left_monotone;exact HR|].
  eapply left_equality;[apply ArithmeticAdditionOrder.commutative|].
  eapply left_equality;[apply arithmetic,multiplication_successor|].
  apply ArithmeticMultiplicationOrder.right_monotone;exact HX.
Defined.
Definition append_range G T b n x
  (HT:derives G (Le (Succ T) (Exp (Mul b n)))) (HX:derives G (Le (Succ x) (Exp b))) :
  derives G (Le (Succ (append T b n x)) (Exp (Mul b (Succ n)))).
Proof.
  eapply right_equality.
  - eapply ArithmeticEquality.transitivity;[apply symmetry,ArithmeticExponentLaws.sum|].
    apply exponential,symmetry;apply arithmetic,multiplication_successor.
  - apply range;assumption.
Defined.
Definition append_digit G T b n x
  (HT:derives G (Le (Succ T) (Exp (Mul b n)))) (HX:derives G (Le (Succ x) (Exp b))) :
  derives G (digitF (append T b n x) b n x).
Proof. apply ArithmeticDigitConstructors.new_digit;assumption. Defined.
Definition power_factor G b i n d (E:derives G (Eq n (Add (Succ i) d))) :
  derives G (Eq (Exp (Mul b n)) (Mul (Exp (Mul b i)) (Mul (Exp b) (Exp (Mul b d))))).
Proof.
  eapply ArithmeticEquality.transitivity;[apply exponential,multiplication_right;exact E|].
  eapply ArithmeticEquality.transitivity;[apply exponential,ArithmeticMultiplicationLaws.distribute_right|].
  eapply ArithmeticEquality.transitivity;[apply ArithmeticExponentLaws.sum|].
  eapply ArithmeticEquality.transitivity;[apply multiplication_left,exponential;apply arithmetic,multiplication_successor|].
  eapply ArithmeticEquality.transitivity;[apply multiplication_left,ArithmeticExponentLaws.sum|].
  apply ArithmeticMultiplicationLaws.associative.
Defined.
Definition aligned_power G b i n d x (E:derives G (Eq n (Add (Succ i) d))) :
  derives G (Eq (Mul (Exp (Mul b n)) x)
    (Mul (Exp (Mul b i)) (Mul (Exp b) (Mul (Exp (Mul b d)) x)))).
Proof.
  eapply ArithmeticEquality.transitivity;[apply multiplication_left,power_factor;exact E|].
  eapply ArithmeticEquality.transitivity;[apply ArithmeticMultiplicationLaws.associative|].
  apply multiplication_right,ArithmeticMultiplicationLaws.associative.
Defined.
Definition old_digit_variables G T b n x i y
  (HI:derives G (Le (Succ (Var i)) (Var n)))
  (HD:derives G (digitF (Var T) (Var b) (Var i) (Var y))) :
  derives G (digitF (append (Var T) (Var b) (Var n) (Var x)) (Var b) (Var i) (Var y)).
Proof.
  eapply ex_elim;[apply ArithmeticOrderDifference.total;exact HI|].
  unfold shift_formula;rewrite !bounded_digit_rename;cbn [rename_term append].
  eapply ArithmeticDigitConstructors.table_equality.
  - apply symmetry,addition_right;apply aligned_power with (d:=Var 0);eapply and_right;apply here.
  - apply ArithmeticDigitConstructors.aligned.
    pose proof (renaming _ _ S HD) as HR;rewrite bounded_digit_rename in HR;cbn [rename_term] in HR.
    apply under;exact HR.
Defined.
Definition old_digit_all : derives [] (All (All (All (All (All (All
  (Imp (Le (Succ (Var 1)) (Var 3))
    (Imp (digitF (Var 5) (Var 4) (Var 1) (Var 0))
      (digitF (append (Var 5) (Var 4) (Var 3) (Var 2)) (Var 4) (Var 1) (Var 0)))))))))).
Proof. apply all_intro,all_intro,all_intro,all_intro,all_intro,all_intro,imp_intro,imp_intro;
  apply old_digit_variables;[apply under,here|apply here]. Defined.
Definition old_digit G T b n x i y (HI:derives G (Le (Succ i) n)) (HD:derives G (digitF T b i y)) :
  derives G (digitF (append T b n x) b i y).
Proof.
  pose proof (all_elim G _ T (closed G _ old_digit_all)) as D1.
  pose proof (all_elim G _ b D1) as D2.
  pose proof (all_elim G _ n D2) as D3.
  pose proof (all_elim G _ x D3) as D4.
  pose proof (all_elim G _ i D4) as D5.
  pose proof (all_elim G _ y D5) as D6.
  cbn [inst subst_formula subst_term replace_zero lift_subst] in D6.
  rewrite !bounded_digit_subst in D6;unfold append in D6.
  repeat (progress (rewrite ?lift_shift,?instantiate_shift_term in D6;
    cbn [subst_term replace_zero lift_subst shift_term rename_term] in D6)).
  exact (imp_elim _ _ _ (imp_elim _ _ _ D6 HI) HD).
Defined.
End ArithmeticTableAppend.
Print Assumptions ArithmeticTableAppend.append_range.
Print Assumptions ArithmeticTableAppend.append_digit.
Print Assumptions ArithmeticTableAppend.old_digit.
