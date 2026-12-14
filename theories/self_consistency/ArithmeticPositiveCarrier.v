(** Increasing only the carrier of a fixed positive formula preserves its
    truth by an actual EA deduction. The table and the operator stay literal. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDomainDeductions ArithmeticPositiveSyntax.
Module ArithmeticPositiveCarrier.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
  ArithmeticPositiveSyntax.ArithmeticPositiveSyntax.
Definition monotone p : forall G T n m,derives G (Le n m)->derives G (formula_of p T n)->derives G (formula_of p T m).
Proof.
  induction p;intros G T n m HL HP;cbn [formula_of] in *.
  - exact HP.
  - apply and_intro;[eapply transitive;[eapply and_left;exact HP|exact HL]|eapply and_right;exact HP].
  - apply and_intro;[eapply IHp1|eapply IHp2];try exact HL;[eapply and_left|eapply and_right];exact HP.
  - eapply or_elim;[exact HP|apply or_left;eapply IHp1|apply or_right;eapply IHp2];
      [apply under;exact HL|apply here|apply under;exact HL|apply here].
  - pose proof (fresh_all G _ HP) as D.
    pose proof (renaming _ _ S HL) as K.
    apply all_intro,imp_intro;eapply IHp;[apply under;exact K|].
    eapply imp_elim;[apply under;exact D|apply here].
  - pose proof (renaming _ _ S HL) as K.
    eapply ex_elim;[exact HP|].
    apply fresh_exists,and_intro;[eapply and_left;apply here|].
    eapply IHp;[apply under;exact K|eapply and_right;apply here].
Defined.
End ArithmeticPositiveCarrier.
Print Assumptions ArithmeticPositiveCarrier.monotone.
