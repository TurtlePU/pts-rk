(** Outside the first inserted interval, a later gap exchanges with a
    prefix. Two separated gaps can have an index action that is realized by
    no single insertion. All index statements are deductions in EA. *)
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticAdditionOrder
 ArithmeticAdditionAssociativity ArithmeticDiscreteOrder ArithmeticIndexOffset.
Module ArithmeticIndexOffsetExchange.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticIndexOffset.ArithmeticIndexOffset.
Local Abbreviation one:=(Succ Zero).
Local Abbreviation two:=(Succ one).
Local Abbreviation three:=(Succ two).

Definition exchange G a c d i u v (prefix:derives G (offset Zero a i u))
  (later:derives G (offset (Add c a) d u v)) :
  derives G (Or (And (offset c d i i) (offset Zero a i v))
                (And (offset c d i (Add i d)) (offset Zero a (Add i d) v))).
Proof.
  pose proof (above_value G Zero a i u (zero G i) prefix) as first.
  eapply or_elim;[apply (ArithmeticDiscreteOrder.compare G c i)| |].
  - apply or_right,and_intro;[apply or_right,and_intro;[apply here|apply eq_reflexivity]|].
    apply or_right,and_intro;[apply zero|].
    eapply ArithmeticEquality.transitivity;[eapply above_value;[|apply under;exact later]|].
    + eapply right_equality;[apply symmetry,under;exact first|apply ArithmeticAdditionOrder.left_monotone,here].
    + eapply ArithmeticEquality.transitivity;[apply addition;[apply under;exact first|apply eq_reflexivity]|].
      eapply ArithmeticEquality.transitivity;[apply ArithmeticAdditionAssociativity.associative|].
      eapply ArithmeticEquality.transitivity;[apply addition;[apply eq_reflexivity|apply ArithmeticAdditionOrder.commutative]|].
      apply symmetry,ArithmeticAdditionAssociativity.associative.
  - apply or_left,and_intro;[apply or_left,and_intro;[apply here|apply eq_reflexivity]|].
    apply or_right,and_intro;[apply zero|].
    eapply ArithmeticEquality.transitivity;[eapply below_value;[|apply under;exact later]|apply under;exact first].
    eapply left_equality;[apply successor,symmetry,under;exact first|].
    eapply left_equality;[apply ArithmeticSuccessorDeductions.left_successor|apply ArithmeticAdditionOrder.left_monotone,here].
Defined.

Local Definition add_one G t : derives G (Eq (Succ t) (Add t one)).
Proof. apply symmetry;eapply ArithmeticEquality.transitivity;[apply arithmetic,addition_successor|apply successor;apply arithmetic,addition_zero]. Defined.
Definition two_gaps G : derives G (And (offset Zero one Zero one) (And (offset two one one one)
                        (And (offset Zero one one two) (offset two one two three)))).
Proof.
  apply and_intro;[apply or_right,and_intro;[apply reflexive|apply add_one]|].
  apply and_intro;[apply or_left,and_intro;[apply reflexive|apply eq_reflexivity]|].
  apply and_intro;apply or_right,and_intro;first [apply zero|apply reflexive|apply add_one].
Defined.
Definition no_single G k b : derives G (Not (And (offset k b Zero one) (offset k b one three))).
Proof.
  apply imp_intro. match goal with |- derives (?h::?J) _ => pose proof (here J h) as pair end.
  eapply or_elim;[apply (ArithmeticDiscreteOrder.compare _ k Zero)| |].
  - pose proof (above_value _ k b Zero one (here _ _) (under _ _ _ (and_left _ _ _ pair))) as first.
    pose proof (above_value _ k b one three (successor_right _ _ _ (here _ _)) (under _ _ _ (and_right _ _ _ pair))) as second.
    match goal with |- derives ?J _ => assert (conflict:derives J (Eq three two)) end.
    { eapply ArithmeticEquality.transitivity;[exact second|].
      eapply ArithmeticEquality.transitivity;[apply ArithmeticSuccessorDeductions.left_successor|apply successor,symmetry;exact first]. }
    eapply imp_elim;[apply arithmetic,successor_nonzero|].
    eapply imp_elim;[apply arithmetic,successor_injective|]. eapply imp_elim;[apply arithmetic,successor_injective|exact conflict].
  - eapply imp_elim;[apply arithmetic,successor_nonzero|].
    exact (below_value _ k b Zero one (here _ _) (under _ _ _ (and_left _ _ _ pair))).
Defined.
End ArithmeticIndexOffsetExchange.
Print Assumptions ArithmeticIndexOffsetExchange.exchange.
Print Assumptions ArithmeticIndexOffsetExchange.two_gaps.
Print Assumptions ArithmeticIndexOffsetExchange.no_single.
