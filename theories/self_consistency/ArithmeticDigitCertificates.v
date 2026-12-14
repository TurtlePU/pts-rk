(** The original unbounded digit predicate has an equivalent bounded form
    inside EA. This preserves every accepted certificate and bounds its value
    by the table; it is not an appeal to standard-natural digit correctness. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
  ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
  ArithmeticTableDigits ArithmeticTraceSyntax ArithmeticBoundedDigits ArithmeticDigitBounds
  ArithmeticDigitSubstitution ArithmeticBoundedDigitSubstitution.
Module ArithmeticDigitCertificates.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
  ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticTableDigits.ArithmeticTableDigits ArithmeticTraceSyntax.ArithmeticTraceSyntax
  ArithmeticBoundedDigits.ArithmeticBoundedDigits ArithmeticDigitBounds.ArithmeticDigitBounds
  ArithmeticDigitSubstitution.ArithmeticDigitSubstitution
  ArithmeticBoundedDigitSubstitution.ArithmeticBoundedDigitSubstitution.
Definition variables G T b i x
  (H:derives G (functional (digit_formula (Var T) (Var b) (Var i) (Var x)))) :
  derives G (And (digitF (Var T) (Var b) (Var i) (Var x)) (Le (Var x) (Var T))).
Proof.
  eapply ex_elim;[exact H|].
  eapply ex_elim;[apply here|].
  eapply ex_elim;[apply here|].
  match goal with |-derives (?A::?C) _=>pose proof (here C A) as HB end.
  match goal with |-derives ?C _=>
    assert (HQ:derives C (Le (Var 2) (Var (3+T)))) by
      (eapply quotient_bound;[apply positive|eapply and_left;exact HB]);
    assert (HR:derives C (Le (Var 1) (Var (3+T)))) by
      (eapply remainder_bound;eapply and_left;exact HB);
    assert (HK:derives C (Le (Var 0) (Var (3+T)))) by
      (eapply transitive;[eapply quotient_bound;
        [apply positive|eapply and_left;eapply and_right;eapply and_right;exact HB]|exact HQ]);
    assert (HX:derives C (Le (Var (3+x)) (Var (3+T)))) by
      (eapply transitive;[eapply remainder_bound;
        eapply and_left;eapply and_right;eapply and_right;exact HB|exact HQ]) end.
  apply and_intro;[|exact HX].
  apply (ex_intro _ _ (Var 2)),and_intro;[exact HQ|].
  apply (ex_intro _ _ (Var 1)),and_intro;[exact HR|].
  apply (ex_intro _ _ (Var 0)),and_intro;[exact HK|exact HB].
Defined.
Definition forget_variables G T b i x
  (H:derives G (digitF (Var T) (Var b) (Var i) (Var x))) :
  derives G (functional (digit_formula (Var T) (Var b) (Var i) (Var x))).
Proof.
  eapply ex_elim;[exact H|].
  eapply ex_elim;[eapply and_right;apply here|].
  eapply ex_elim;[eapply and_right;apply here|].
  apply (ex_intro _ _ (Var 2)),(ex_intro _ _ (Var 1)),(ex_intro _ _ (Var 0)).
  eapply and_right;apply here.
Defined.
Definition bounded_universal : derives [] (All (All (All (All
  (Imp (functional (digit_formula (Var 3) (Var 2) (Var 1) (Var 0)))
    (And (digitF (Var 3) (Var 2) (Var 1) (Var 0)) (Le (Var 0) (Var 3)))))))).
Proof. apply all_intro,all_intro,all_intro,all_intro,imp_intro;apply variables,here. Defined.
Definition forget_universal : derives [] (All (All (All (All
  (Imp (digitF (Var 3) (Var 2) (Var 1) (Var 0))
    (functional (digit_formula (Var 3) (Var 2) (Var 1) (Var 0)))))))).
Proof. apply all_intro,all_intro,all_intro,all_intro,imp_intro;apply forget_variables,here. Defined.
Ltac specialize_four D T b i x :=
  let K1:=fresh "K1" in let K2:=fresh "K2" in let K3:=fresh "K3" in let K4:=fresh "K4" in
  pose proof (all_elim _ _ T D) as K1;pose proof (all_elim _ _ b K1) as K2;
  pose proof (all_elim _ _ i K2) as K3;pose proof (all_elim _ _ x K3) as K4;
  clear D K1 K2 K3;rename K4 into D;
  cbn [inst subst_formula subst_term replace_zero lift_subst] in D;
  rewrite !digit_subst,!bounded_digit_subst in D;
  repeat (progress (rewrite ?lift_shift,?instantiate_shift_term in D;
    cbn [subst_term replace_zero lift_subst shift_term rename_term] in D)).
Definition bounded_certificate G T b i x (H:derives G (functional (digit_formula T b i x))) :
  derives G (And (digitF T b i x) (Le x T)).
Proof.
  pose proof (closed G _ bounded_universal) as D.
  specialize_four D T b i x;exact (imp_elim _ _ _ D H).
Defined.
Definition forget_bounds G T b i x (H:derives G (digitF T b i x)) :
  derives G (functional (digit_formula T b i x)).
Proof.
  pose proof (closed G _ forget_universal) as D.
  specialize_four D T b i x;exact (imp_elim _ _ _ D H).
Defined.
Definition equivalent G T b i x : derives G (Iff (functional (digit_formula T b i x)) (digitF T b i x)).
Proof. apply and_intro;apply imp_intro;
  [eapply and_left;apply bounded_certificate,here|apply forget_bounds,here]. Defined.
End ArithmeticDigitCertificates.
Print Assumptions ArithmeticDigitCertificates.bounded_certificate.
Print Assumptions ArithmeticDigitCertificates.forget_bounds.
Print Assumptions ArithmeticDigitCertificates.equivalent.
