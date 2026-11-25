(** The opposite orientation of ordered insertion completion. All three
    supplied edges are retained; the fourth is constructed inside EA. *)
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticDiscreteOrder ArithmeticIndexBump.
Module ArithmeticIndexReverseCompletion.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticIndexBump.ArithmeticIndexBump.
Definition complete G k j i a b u (HK:derives G (Le k j))
  (H1:derives G (bump j i a)) (H3:derives G (bump k i b)) (H4:derives G (bump (Succ j) b u)) :
  derives G (bump k a u).
Proof.
  eapply or_elim;[apply (compare G k a)| |].
  - apply or_right,and_intro;[apply here|apply symmetry].
    eapply square;[apply under;exact HK|apply under;exact H1| |apply under;exact H3|apply under;exact H4].
    apply or_right,and_intro;[apply here|apply eq_reflexivity].
  - apply or_left,and_intro;[apply here|apply symmetry].
    eapply square;[apply under;exact HK|apply under;exact H1| |apply under;exact H3|apply under;exact H4].
    apply or_left,and_intro;[apply here|apply eq_reflexivity].
Defined.
End ArithmeticIndexReverseCompletion.
Print Assumptions ArithmeticIndexReverseCompletion.complete.
