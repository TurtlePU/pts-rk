(** Charge both kinds of actual return. A newly exposed function may
    restart anywhere in the bounded source table. A literal function
    takes one predecessor row, even when the classifier grade is equal. *)
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticMultiplicationOrder ArithmeticSuccessorDeductions
 ArithmeticGuardedMixedChain ArithmeticGuardedReturnPlateau ArithmeticGuardedMixedCharge.
Module ArithmeticGuardedReturnCost.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation link:=ArithmeticGuardedMixedChain.link.
Definition weight cap grade row:=Add (Mul (Succ cap) grade) row.
Definition rank_step G k l i j (edge:link G k l i j):
 derives G (if ArithmeticGuardedMixedChain.charged _ _ _ _ _ edge then Le (Succ j) i else Le j i).
Proof.
 destruct edge as [P Q Z s t b x h y d c X H Y D ch A u B v mq mz ip iq r r1 operator ret shape dep ctx ct g0 g1 num].
 destruct ch;cbn.
 - eapply right_equality;[exact g0|]. eapply left_equality;[apply successor;exact g1|].
   exact (ArithmeticGuardedReturnPlateau.strict G P Q Z s t b x h y d c X H Y D mz ip iq r r1 dep ctx ct A u mq shape ret).
 - eapply right_equality;[exact g0|]. eapply left_equality;[exact g1|].
   exact (and_right _ _ _ (ArithmeticGuardedReturnPlateau.next G P Q Z s t b x h y d c X H Y D mz ip iq r r1 dep ctx ct)).
Defined.
Definition changed G cap i j before after (drop:derives G (Le (Succ j) i)) (fits:derives G (Le after cap)):
 derives G (Le (Succ (weight cap j after)) (weight cap i before)).
Proof.
 unfold weight. eapply left_equality;[apply arithmetic,addition_successor|].
 eapply transitive;[apply ArithmeticAdditionOrder.right_monotone,ArithmeticSuccessorDeductions.successor_monotone;exact fits|].
 eapply transitive;[|apply ArithmeticAdditionCancellation.extend_right].
 eapply left_equality;[apply arithmetic,multiplication_successor|].
 apply ArithmeticMultiplicationOrder.right_monotone,drop.
Defined.
Definition literal G cap i j before after (rank:derives G (Le j i)) (strict:derives G (Le (Succ after) before)):
 derives G (Le (Succ (weight cap j after)) (weight cap i before)).
Proof. unfold weight;eapply left_equality;[apply arithmetic,addition_successor|].
 apply ArithmeticAdditionOrder.monotone;[apply ArithmeticMultiplicationOrder.right_monotone;exact rank|exact strict]. Defined.
Definition clock G k l i j (edge:link G k l i j) cap before after:=
 if ArithmeticGuardedMixedChain.charged _ _ _ _ _ edge then Le after cap else Le (Succ after) before.
Definition transition G k l i j (edge:link G k l i j) cap before after (source:derives G (clock G k l i j edge cap before after)):
 derives G (Le (Succ (weight cap j after)) (weight cap i before)).
Proof.
 pose proof (rank_step _ _ _ _ _ edge) as rank. unfold clock in source.
 destruct (ArithmeticGuardedMixedChain.charged _ _ _ _ _ edge);
 [apply changed|apply literal];assumption.
Defined.
End ArithmeticGuardedReturnCost.
Print Assumptions ArithmeticGuardedReturnCost.transition.
