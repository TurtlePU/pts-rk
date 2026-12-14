(** Internal construction and aligned extension of the original digit
    certificates. These deductions will preserve the older rows when a table
    receives a new digit. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
  ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticTableDigits
  ArithmeticTraceSyntax ArithmeticDigitSubstitution ArithmeticDigitCertificates ArithmeticBoundedDigits
  ArithmeticAdditionOrder ArithmeticAdditionAssociativity ArithmeticMultiplicationLaws ArithmeticBoundedDigitSubstitution.
Module ArithmeticDigitConstructors.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
  ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticTableDigits.ArithmeticTableDigits ArithmeticTraceSyntax.ArithmeticTraceSyntax
  ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticDigitCertificates.ArithmeticDigitCertificates
  ArithmeticBoundedDigits.ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution.ArithmeticBoundedDigitSubstitution.
Lemma close_up3 t q r k : subst_term (replace_zero k)
  (subst_term (lift_subst (replace_zero r))
    (subst_term (lift_subst (lift_subst (replace_zero q))) (up3 t)))=t.
Proof.
  unfold up3;induction t;cbn [Nat.add rename_term subst_term lift_subst replace_zero shift_term] in *;
    congruence.
Qed.
Definition introduce G T b i x q r k
  (HT:derives G (Eq T (Add (Mul (Exp (Mul b i)) q) r)))
  (HR:derives G (Le (Succ r) (Exp (Mul b i))))
  (HQ:derives G (Eq q (Add (Mul (Exp b) k) x)))
  (HX:derives G (Le (Succ x) (Exp b))) :
  derives G (functional (digit_formula T b i x)).
Proof.
  apply (ex_intro _ _ q),(ex_intro _ _ r),(ex_intro _ _ k).
  cbn [inst functional digit_formula subst_formula subst_term lift_subst replace_zero up3].
  rewrite !close_up3.
  repeat (progress (rewrite ?subst_rename_term,?instantiate_shift_term,?lift_shift;
    cbn [subst_term lift_subst replace_zero];rewrite ?subst_term_identity)).
  repeat apply and_intro;assumption.
Defined.
Definition bounded_introduce G T b i x q r k
  (HT:derives G (Eq T (Add (Mul (Exp (Mul b i)) q) r)))
  (HR:derives G (Le (Succ r) (Exp (Mul b i))))
  (HQ:derives G (Eq q (Add (Mul (Exp b) k) x)))
  (HX:derives G (Le (Succ x) (Exp b))) : derives G (digitF T b i x).
Proof. eapply and_left;apply bounded_certificate;eapply introduce;eassumption. Defined.
Definition new_digit G T b i x
  (HT:derives G (Le (Succ T) (Exp (Mul b i))))
  (HX:derives G (Le (Succ x) (Exp b))) :
  derives G (digitF (Add T (Mul (Exp (Mul b i)) x)) b i x).
Proof.
  apply (bounded_introduce _ _ _ _ _ x T Zero).
  - apply ArithmeticAdditionOrder.commutative.
  - exact HT.
  - apply symmetry;eapply ArithmeticEquality.transitivity;[apply addition_left;apply arithmetic,multiplication_zero|].
    apply ArithmeticAdditionOrder.left_zero.
  - exact HX.
Defined.
Definition quotient_extension G T a q r e (H:derives G (Eq T (Add (Mul a q) r))) :
  derives G (Eq (Add T (Mul a e)) (Add (Mul a (Add q e)) r)).
Proof.
  eapply ArithmeticEquality.transitivity;[apply addition_left;exact H|].
  eapply ArithmeticEquality.transitivity;[apply ArithmeticMultiplicationLaws.permute|].
  apply addition_left,symmetry,ArithmeticMultiplicationLaws.distribute_right.
Defined.
Definition remainder_extension G q b k x e (H:derives G (Eq q (Add (Mul b k) x))) :
  derives G (Eq (Add q (Mul b e)) (Add (Mul b (Add k e)) x)).
Proof. apply quotient_extension;exact H. Defined.
Definition aligned_variables G T b i x e
  (H:derives G (functional (digit_formula (Var T) (Var b) (Var i) (Var x)))) :
  derives G (digitF (Add (Var T) (Mul (Exp (Mul (Var b) (Var i))) (Mul (Exp (Var b)) (Var e))))
    (Var b) (Var i) (Var x)).
Proof.
  eapply ex_elim;[exact H|].
  eapply ex_elim;[apply here|].
  eapply ex_elim;[apply here|].
  unfold shift_formula;rewrite !bounded_digit_rename;cbn [rename_term].
  apply (bounded_introduce _ _ _ _ _ (Add (Var 2) (Mul (Exp (Var (3+b))) (Var (3+e))))
    (Var 1) (Add (Var 0) (Var (3+e)))).
  - apply quotient_extension;eapply and_left;apply here.
  - eapply and_left;eapply and_right;apply here.
  - apply remainder_extension;eapply and_left;eapply and_right;eapply and_right;apply here.
  - eapply and_right;eapply and_right;eapply and_right;apply here.
Defined.
Definition aligned_all : derives [] (All (All (All (All (All
  (Imp (functional (digit_formula (Var 4) (Var 3) (Var 2) (Var 1)))
    (digitF (Add (Var 4) (Mul (Exp (Mul (Var 3) (Var 2))) (Mul (Exp (Var 3)) (Var 0))))
      (Var 3) (Var 2) (Var 1)))))))).
Proof. apply all_intro,all_intro,all_intro,all_intro,all_intro,imp_intro,aligned_variables,here. Defined.
Definition aligned G T b i x e (H:derives G (digitF T b i x)) :
  derives G (digitF (Add T (Mul (Exp (Mul b i)) (Mul (Exp b) e))) b i x).
Proof.
  pose proof (all_elim G _ T (closed G _ aligned_all)) as D1.
  pose proof (all_elim G _ b D1) as D2.
  pose proof (all_elim G _ i D2) as D3.
  pose proof (all_elim G _ x D3) as D4.
  pose proof (all_elim G _ e D4) as D5.
  cbn [inst subst_formula subst_term replace_zero lift_subst] in D5.
  rewrite !digit_subst,!bounded_digit_subst in D5.
  repeat (progress (rewrite ?lift_shift,?instantiate_shift_term in D5;
    cbn [subst_term replace_zero lift_subst shift_term rename_term] in D5)).
  apply (imp_elim _ _ _ D5),forget_bounds;exact H.
Defined.
Definition table_equality G T U b i x (E:derives G (Eq T U)) (H:derives G (digitF T b i x)) :
  derives G (digitF U b i x).
Proof.
  pose proof (eq_subst G T U (digitF (Var 0) (shift_term b) (shift_term i) (shift_term x))) as D.
  unfold inst in D;rewrite !bounded_digit_subst in D.
  cbn [subst_term replace_zero] in D;rewrite !instantiate_shift_term in D;exact (D E H).
Defined.
End ArithmeticDigitConstructors.
Print Assumptions ArithmeticDigitConstructors.introduce.
Print Assumptions ArithmeticDigitConstructors.new_digit.
Print Assumptions ArithmeticDigitConstructors.aligned_variables.
Print Assumptions ArithmeticDigitConstructors.aligned.
