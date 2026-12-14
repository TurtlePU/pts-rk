(** Complete the fourth numerical insertion edge from the other three.
    The existing ordered-square deduction supplies the forced output value. *)
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticDiscreteOrder ArithmeticIndexBump.
Module ArithmeticIndexCompletion.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticIndexBump.ArithmeticIndexBump.
Definition complete G k j i a b u (HK:derives G (Le k j))
  (H1:derives G (bump j i a)) (H2:derives G (bump k a u)) (H3:derives G (bump k i b)) :
  derives G (bump (Succ j) b u).
Proof.
  eapply or_elim;[apply (compare G (Succ j) b)| |].
  - apply or_right,and_intro;[apply here|].
    eapply square;[apply under;exact HK|apply under;exact H1|apply under;exact H2|apply under;exact H3|].
    apply or_right,and_intro;[apply here|apply eq_reflexivity].
  - apply or_left,and_intro;[apply here|].
    eapply square;[apply under;exact HK|apply under;exact H1|apply under;exact H2|apply under;exact H3|].
    apply or_left,and_intro;[apply here|apply eq_reflexivity].
Defined.
End ArithmeticIndexCompletion.
Print Assumptions ArithmeticIndexCompletion.complete.
