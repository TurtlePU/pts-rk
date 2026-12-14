(** Uniqueness of the ORIGINAL arithmetic table digit predicate, proved using
    actual EA deductions for the two supplied quotient/remainder certificates. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
  ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
  ArithmeticDivisionUniqueness ArithmeticTableDigits ArithmeticTraceSyntax ArithmeticDigitSubstitution.
Module ArithmeticDigitUniqueness.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
  ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticDivisionUniqueness.ArithmeticDivisionUniqueness ArithmeticTableDigits.ArithmeticTableDigits
  ArithmeticTraceSyntax.ArithmeticTraceSyntax ArithmeticDigitSubstitution.ArithmeticDigitSubstitution.
Definition part T a b x q r k:=And (Eq T (Add (Mul a q) r))
  (And (Le (Succ r) a) (And (Eq q (Add (Mul b k) x)) (Le (Succ x) b))).
Definition parts_unique G T a b x y q r k q' r' k'
  (H:derives G (part T a b x q r k)) (K:derives G (part T a b y q' r' k')) :
  derives G (Eq x y).
Proof.
  assert (HQ:derives G (Eq q q')).
  { eapply quotient with (T:=T) (a:=a) (r:=r) (r':=r').
    - eapply and_left;exact H.
    - eapply and_left;eapply and_right;exact H.
    - eapply and_left;exact K.
    - eapply and_left;eapply and_right;exact K. }
  eapply remainder with (T:=q) (a:=b) (q:=k) (q':=k').
  - eapply and_left;eapply and_right;eapply and_right;exact H.
  - eapply and_right;eapply and_right;eapply and_right;exact H.
  - eapply ArithmeticEquality.transitivity;[exact HQ|].
    eapply and_left;eapply and_right;eapply and_right;exact K.
  - eapply and_right;eapply and_right;eapply and_right;exact K.
Defined.
Ltac carry_shift H name := match goal with |-derives (?A::?G) _=>
  pose proof (under _ A _ (renaming _ _ S H)) as name end.
Definition variables G T b i x y
  (H:derives G (functional (digit_formula (Var T) (Var b) (Var i) (Var x))))
  (K:derives G (functional (digit_formula (Var T) (Var b) (Var i) (Var y)))) :
  derives G (Eq (Var x) (Var y)).
Proof.
  eapply ex_elim;[exact H|];carry_shift K K1.
  eapply ex_elim;[apply here|];carry_shift K1 K2.
  eapply ex_elim;[apply here|];carry_shift K2 K3.
  match goal with |-derives (?A::?G) _=>pose proof (here G A) as H0 end.
  eapply ex_elim;[exact K3|];carry_shift H0 H1.
  eapply ex_elim;[apply here|];carry_shift H1 H2.
  eapply ex_elim;[apply here|];carry_shift H2 H3.
  eapply parts_unique;[exact H3|apply here].
Defined.
Definition universal : derives [] (All (All (All (All (All
  (Imp (functional (digit_formula (Var 4) (Var 3) (Var 2) (Var 1)))
    (Imp (functional (digit_formula (Var 4) (Var 3) (Var 2) (Var 0))) (Eq (Var 1) (Var 0))))))))).
Proof.
  apply all_intro,all_intro,all_intro,all_intro,all_intro,imp_intro,imp_intro.
  eapply variables;[apply under,here|apply here].
Defined.
Definition unique G T b i x y
  (H:derives G (functional (digit_formula T b i x)))
  (K:derives G (functional (digit_formula T b i y))) : derives G (Eq x y).
Proof.
  pose proof (all_elim G _ T (closed G _ universal)) as D1.
  pose proof (all_elim G _ b D1) as D2.
  pose proof (all_elim G _ i D2) as D3.
  pose proof (all_elim G _ x D3) as D4.
  pose proof (all_elim G _ y D4) as D5.
  cbn [inst subst_formula subst_term replace_zero lift_subst] in D5.
  rewrite !digit_subst in D5.
  repeat (progress (rewrite ?lift_shift,?instantiate_shift_term in D5;
    cbn [subst_term replace_zero lift_subst shift_term rename_term] in D5)).
  exact (imp_elim _ _ _ (imp_elim _ _ _ D5 H) K).
Defined.
End ArithmeticDigitUniqueness.
Print Assumptions ArithmeticDigitUniqueness.variables.
Print Assumptions ArithmeticDigitUniqueness.universal.
Print Assumptions ArithmeticDigitUniqueness.unique.
