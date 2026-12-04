(** Actual bounded digit existence, from two internally constructed divisions.
    Both the original certificate and its bounded form retain their literal
    syntax; no evaluator function or native-truth premise is introduced. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
  ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
  ArithmeticBoundedDigits ArithmeticDigitBounds ArithmeticDigitCertificates ArithmeticBoundedDigitSubstitution
  ArithmeticDivisionTotality ArithmeticDigitSubstitution ArithmeticTableDigits ArithmeticTraceSyntax.
Module ArithmeticDigitTotality.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
  ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticBoundedDigits.ArithmeticBoundedDigits ArithmeticDigitBounds.ArithmeticDigitBounds
  ArithmeticDigitCertificates.ArithmeticDigitCertificates
  ArithmeticBoundedDigitSubstitution.ArithmeticBoundedDigitSubstitution
  ArithmeticDivisionTotality.ArithmeticDivisionTotality ArithmeticDigitSubstitution.ArithmeticDigitSubstitution
  ArithmeticTableDigits.ArithmeticTableDigits ArithmeticTraceSyntax.ArithmeticTraceSyntax.
Definition total_variables G T b i : derives G (BEx (Var T)
  (digitF (Var (S T)) (Var (S b)) (Var (S i)) (Var 0))).
Proof.
  eapply ex_elim;[apply ArithmeticDivisionTotality.total with (T:=Var T) (a:=Exp (Mul (Var b) (Var i)));apply positive|].
  eapply ex_elim;[eapply and_right;apply here|].
  eapply ex_elim;[apply ArithmeticDivisionTotality.total with (T:=Var 1) (a:=Exp (Var (2+b)));apply positive|].
  eapply ex_elim;[eapply and_right;apply here|].
  match goal with |-derives ?C _=>
    assert (HQ:derives C (Le (Var 3) (Var (4+T)))) by
      (eapply and_left;apply under,under,under,here);
    assert (HR:derives C (Le (Var 2) (Var (4+T)))) by
      (eapply and_left;apply under,under,here);
    assert (HK:derives C (Le (Var 1) (Var (4+T)))) by
      (eapply transitive;[eapply and_left;apply under,here|exact HQ]);
    assert (HX:derives C (Le (Var 0) (Var (4+T)))) by
      (eapply transitive;[eapply and_left;apply here|exact HQ]);
    assert (HE:derives C (certificate (Var (4+T))
      (Exp (Mul (Var (4+b)) (Var (4+i)))) (Var 3) (Var 2))) by
      (eapply and_right;apply under,under,here);
    assert (HF:derives C (certificate (Var 3) (Exp (Var (4+b))) (Var 1) (Var 0))) by
      (eapply and_right;apply here) end.
  apply (ex_intro _ _ (Var 0)),and_intro;[exact HX|].
  apply (ex_intro _ _ (Var 3)),and_intro;[exact HQ|].
  apply (ex_intro _ _ (Var 2)),and_intro;[exact HR|].
  apply (ex_intro _ _ (Var 1)),and_intro;[exact HK|].
  apply and_intro;[eapply and_left;exact HE|].
  apply and_intro;[eapply and_right;exact HE|exact HF].
Defined.
Definition total_all : derives [] (All (All (All (BEx (Var 2)
  (digitF (Var 3) (Var 2) (Var 1) (Var 0)))))).
Proof. apply all_intro,all_intro,all_intro,total_variables. Defined.
Definition total G T b i : derives G (BEx T
  (digitF (shift_term T) (shift_term b) (shift_term i) (Var 0))).
Proof.
  pose proof (all_elim G _ T (closed G _ total_all)) as D1.
  pose proof (all_elim G _ b D1) as D2.
  pose proof (all_elim G _ i D2) as D3.
  cbn [inst subst_formula subst_term replace_zero lift_subst] in D3.
  rewrite !bounded_digit_subst in D3.
  repeat (progress (rewrite ?lift_shift,?instantiate_shift_term in D3;
    cbn [subst_term replace_zero lift_subst shift_term rename_term] in D3)).
  exact D3.
Defined.
End ArithmeticDigitTotality.
Print Assumptions ArithmeticDigitTotality.total.
