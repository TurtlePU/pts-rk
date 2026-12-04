(** Equal Natural values have equal original numeral codes, inside EA. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticCheckerProgram
  ArithmeticCheckerFacts ArithmeticNaturalFunctionality ArithmeticPositiveLower ArithmeticPositiveInjectivity.
Module ArithmeticNaturalInjectivity.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
  ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticNaturalFunctionality.ArithmeticNaturalFunctionality.
Definition positive_value_zero G W T n x (HL:derives G (model W T n))
  (HF:derives G (fact T n Positive [x;Zero])) : derives G Bot.
Proof. eapply imp_elim;[apply arithmetic,successor_nonzero|].
  eapply forward;[apply arithmetic,order_zero|eapply ArithmeticPositiveLower.positive_lower;[exact HL|exact HF]]. Defined.
Definition natural_injective G W T x y z (HL:derives G (model W T (Succ W)))
  (HF:derives G (fact T (Succ W) Natural [x;y]))
  (HK:derives G (fact T (Succ W) Natural [z;y])) : derives G (Eq x z).
Proof.
  pose proof (natural_view G W T (Succ W) x y HL HF) as Hview.
  pose proof (natural_view G W T (Succ W) z y HL HK) as HZ.
  eapply or_elim;[exact Hview| |].
  - match goal with |-derives (?A::?C) _=>pose proof (here C A) as Hzero end.
    eapply or_elim;[relax HZ| |].
    + eapply ArithmeticEquality.transitivity;[eapply and_left;relax Hzero|apply symmetry;eapply and_left;apply here].
    + apply false_elim;eapply positive_value_zero;[relax HL|].
      eapply two_equal;[apply eq_reflexivity|eapply and_right;relax Hzero|apply here].
  - match goal with |-derives (?A::?C) _=>pose proof (here C A) as Hpositive end.
    eapply or_elim;[relax HZ| |].
    + apply false_elim;eapply positive_value_zero;[relax HL|].
      eapply two_equal;[apply eq_reflexivity|eapply and_right;apply here|relax Hpositive].
    + eapply ArithmeticPositiveInjectivity.positive_injective;[relax HL|relax Hpositive|apply here].
Defined.
End ArithmeticNaturalInjectivity.
Print Assumptions ArithmeticNaturalInjectivity.positive_value_zero.
Print Assumptions ArithmeticNaturalInjectivity.natural_injective.
