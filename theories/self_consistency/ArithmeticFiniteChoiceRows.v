(** Internal row preservation and extension for bounded finite collection. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
  ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDomainDeductions
  ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticFiniteChoiceSyntax ArithmeticBoundedDigits
  ArithmeticBoundedDigitSubstitution ArithmeticDigitSubstitution ArithmeticTableAppend.
Module ArithmeticFiniteChoiceRows.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
  ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticInductionSyntax.ArithmeticInductionSyntax
  ArithmeticFiniteChoiceSyntax.ArithmeticFiniteChoiceSyntax ArithmeticBoundedDigits.ArithmeticBoundedDigits
  ArithmeticBoundedDigitSubstitution.ArithmeticBoundedDigitSubstitution ArithmeticDigitSubstitution.ArithmeticDigitSubstitution
  ArithmeticTableAppend.ArithmeticTableAppend.
Definition value_at R n x := subst_formula (replace_zero x)
  (subst_formula (lift_subst (replace_zero n)) R).
Definition line_intro G R T b V n x (HX:derives G (Le x V)) (HD:derives G (digitF T b n x))
  (HR:derives G (value_at R n x)) : derives G (inst n (line R T b V)).
Proof.
  unfold inst,line;cbn [BEx subst_formula subst_term lift_subst].
  apply (ex_intro _ _ x);cbn [inst subst_formula subst_term lift_subst replace_zero].
  rewrite !bounded_digit_subst;cbn [subst_term lift_subst replace_zero].
  rewrite !lift_shift,!instantiate_shift_term.
  repeat apply and_intro;assumption.
Defined.
Definition preserve G R T b V n x (H:derives G (rows R T b V n)) :
  derives G (rows R (append T b n x) b V n).
Proof.
  pose proof (fresh_all G _ H) as D.
  apply all_intro,imp_intro,imp_intro.
  match goal with |-derives ?C _=>pose proof (here _ _ : derives C
    (Le (Succ (Var 0)) (shift_term n))) as HI end.
  eapply ex_elim;[eapply imp_elim;[eapply imp_elim;[relax D|apply under,here]|apply here]|].
  apply fresh_exists,and_intro;[eapply and_left;apply here|].
  apply and_intro;[|eapply and_right;eapply and_right;apply here].
  apply old_digit.
  - pose proof (renaming _ _ S HI) as HJ;relax HJ.
  - eapply and_left;eapply and_right;apply here.
Defined.
Definition extend G R T b V n x
  (H:derives G (rows R T b V n)) (HX:derives G (Le x V))
  (HT:derives G (Le (Succ T) (Exp (Mul b n))))
  (HW:derives G (Le (Succ x) (Exp b))) (HR:derives G (value_at R n x)) :
  derives G (rows R (append T b n x) b V (Succ n)).
Proof.
  apply ArithmeticPrefixRules.advance;[apply preserve;exact H|].
  apply (line_intro _ _ _ _ _ _ x);[exact HX|apply append_digit;assumption|exact HR].
Defined.
End ArithmeticFiniteChoiceRows.
Print Assumptions ArithmeticFiniteChoiceRows.preserve.
Print Assumptions ArithmeticFiniteChoiceRows.extend.
