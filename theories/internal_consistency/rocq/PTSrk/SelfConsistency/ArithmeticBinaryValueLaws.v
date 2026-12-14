(** Actual EA doubling/parity laws for the original positive numeral clauses. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder
  ArithmeticAdditionOrder ArithmeticCallBounds ArithmeticPositiveCases.
Module ArithmeticBinaryValueLaws.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions
  ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticCallBounds.ArithmeticCallBounds
  ArithmeticPositiveCases.ArithmeticPositiveCases.
Definition double_gap G a b (H:derives G (Le (Succ a) b)) :
  derives G (Le (Succ (Succ (Add a a))) (Add b b)).
Proof. eapply left_equality;[apply double_successor|apply ArithmeticAdditionOrder.monotone;exact H]. Defined.
Definition double_strict G a b (H:derives G (Le (Succ a) b)) :
  derives G (Le (Succ (Add a a)) (Add b b)).
Proof. apply forget_successor,double_gap;exact H. Defined.
Definition double_incompatible G a b (H:derives G (Le (Succ a) b))
  (E:derives G (Eq (Add a a) (Add b b))) : derives G Bot.
Proof. eapply imp_elim;[apply successor_impossible|].
  eapply right_equality;[apply symmetry;exact E|apply double_strict;exact H]. Defined.
Definition double_cancel G a b (E:derives G (Eq (Add a a) (Add b b))) : derives G (Eq a b).
Proof.
  eapply or_elim;[apply compare| |].
  - eapply or_elim;[apply discrete,here|apply here|].
    apply false_elim;eapply double_incompatible;[apply here|apply under,under;exact E].
  - apply false_elim;eapply double_incompatible;[apply here|apply symmetry,under;exact E].
Defined.
Definition parity G a b (E:derives G (Eq (Add a a) (Succ (Add b b)))) : derives G Bot.
Proof.
  eapply or_elim;[apply (compare G a b)| |].
  - eapply imp_elim;[apply successor_impossible|].
    eapply left_equality;[apply under;exact E|apply ArithmeticAdditionOrder.monotone;apply here].
  - eapply imp_elim;[apply successor_impossible|].
    eapply right_equality;[apply under;exact E|apply double_gap,here].
Defined.
Definition digit_cancel G odd a b (E:derives G (Eq (value odd a) (value odd b))) : derives G (Eq a b).
Proof. destruct odd;cbn [value] in E;apply double_cancel;[eapply imp_elim;[apply arithmetic,successor_injective|exact E]|exact E]. Defined.
Definition digit_disjoint G odd other a b (H:odd<>other)
  (E:derives G (Eq (value odd a) (value other b))) : derives G Bot.
Proof. destruct odd,other;try (exfalso;apply H;reflexivity);cbn [value] in E;
  [eapply parity;apply symmetry;exact E|eapply parity;exact E]. Defined.
Definition double_lower G a (H:derives G (Le (Succ Zero) a)) :
  derives G (Le (Succ (Succ Zero)) (Add a a)).
Proof.
  eapply left_equality;[|apply double_gap;exact H].
  apply successor,successor,arithmetic,addition_zero.
Defined.
Definition digit_lower G odd a (H:derives G (Le (Succ Zero) a)) :
  derives G (Le (Succ (Succ Zero)) (value odd a)).
Proof. destruct odd;cbn [value];[apply successor_right|];apply double_lower;exact H. Defined.
Definition digit_not_one G odd a (H:derives G (Le (Succ Zero) a))
  (E:derives G (Eq (value odd a) (Succ Zero))) : derives G Bot.
Proof. eapply imp_elim;[apply successor_impossible|].
  eapply right_equality;[exact E|apply digit_lower;exact H]. Defined.
Definition child_smaller G odd a (H:derives G (Le (Succ Zero) a)) :
  derives G (Le (Succ a) (value odd a)).
Proof.
  assert (D:derives G (Le (Succ a) (Add a a))).
  { eapply left_equality;[|apply ArithmeticAdditionOrder.left_monotone;exact H].
    eapply ArithmeticEquality.transitivity;[apply left_successor|apply successor,ArithmeticAdditionOrder.left_zero]. }
  destruct odd;cbn [value];[apply successor_right|];exact D.
Defined.
End ArithmeticBinaryValueLaws.
Print Assumptions ArithmeticBinaryValueLaws.double_cancel.
Print Assumptions ArithmeticBinaryValueLaws.parity.
Print Assumptions ArithmeticBinaryValueLaws.digit_cancel.
Print Assumptions ArithmeticBinaryValueLaws.digit_disjoint.
Print Assumptions ArithmeticBinaryValueLaws.child_smaller.
