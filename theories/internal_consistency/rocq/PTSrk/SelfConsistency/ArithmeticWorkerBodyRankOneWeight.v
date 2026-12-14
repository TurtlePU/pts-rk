(** At rank one the two recursive siblings are computed on disjoint source
    fields. Their node-count budgets multiply at a beta step and add at every
    other binary constructor. A single exponential in the source code pays
    for either operation along an arbitrarily long application spine. *)
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic StructuralCodes
 ArithmeticCheckerProgram ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticSuccessorDeductions ArithmeticAdditionCancellation ArithmeticAdditionOrder ArithmeticDigitBounds
 ArithmeticMultiplicationLaws ArithmeticMultiplicationOrder ArithmeticProductComparison ArithmeticExponentLaws
 ArithmeticExponentialSlack ArithmeticTermNodesBounds ArithmeticCallBounds ArithmeticPairEnvelope.
Module ArithmeticWorkerBodyRankOneWeight.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Definition rate b:=Succ (Succ b).
Definition weight b t:=Exp (Mul (rate b) t).
Definition monotone G b s t (ST:derives G (Le s t)) : derives G (Le (weight b s) (weight b t)).
Proof. apply ArithmeticExponentLaws.monotone,ArithmeticMultiplicationOrder.right_monotone;exact ST. Defined.
Definition positive G b t : derives G (Le (Succ Zero) (weight b t)).
Proof. apply ArithmeticDigitBounds.positive. Defined.
Definition leaf G b tag a : derives G (Le b (weight b (unary tag a))).
Proof.
 eapply transitive with (t:=weight b (Succ Zero));[|apply monotone,ArithmeticTermNodesBounds.leaf_positive].
 eapply transitive;[|apply ArithmeticCallBounds.forget_successor,ArithmeticExponentLaws.lower].
 eapply right_equality;[apply symmetry,ArithmeticMultiplicationLaws.one_right|apply successor_right,successor_right,reflexive].
Defined.
Definition sum G b i j : derives G (Eq (weight b (Add i j)) (Mul (weight b i) (weight b j))).
Proof. eapply transitivity;[apply exponential,ArithmeticMultiplicationLaws.distribute_right|apply ArithmeticExponentLaws.sum]. Defined.
Definition product G b tag i j : derives G (Le (Mul (weight b i) (weight b j)) (weight b (binary tag i j))).
Proof.
 eapply left_equality;[apply sum|apply monotone,ArithmeticCallBounds.forget_successor,ArithmeticTermNodesBounds.binary_sum].
Defined.
Definition two_more G b s : derives G (Le (Succ (Succ (Mul (rate b) s))) (Mul (rate b) (Succ s))).
Proof.
 eapply right_equality;[apply symmetry,arithmetic,multiplication_successor|].
 eapply left_equality;[eapply transitivity;[apply arithmetic,addition_successor|apply successor,ArithmeticExponentLaws.addition_one]|].
 apply ArithmeticAdditionOrder.monotone;[apply reflexive|apply successor_monotone,successor_monotone,zero].
Defined.
Definition node G b tag i j : derives G (Le (Succ (Add (weight b i) (weight b j))) (weight b (binary tag i j))).
Proof.
 pose (z:=Mul (rate b) (Add i j)).
 eapply transitive with (t:=ArithmeticPairEnvelope.next (Exp z)).
 - eapply left_equality;[apply ArithmeticSuccessorDeductions.left_successor|].
   apply ArithmeticAdditionOrder.monotone.
   + apply successor_monotone,monotone,ArithmeticAdditionCancellation.extend_right.
   + apply successor_right,monotone,ArithmeticDigitBounds.extend_left.
 - eapply transitive;[apply ArithmeticExponentialSlack.next_exponential|].
   apply ArithmeticExponentLaws.monotone;eapply transitive;[apply two_more|].
   apply ArithmeticMultiplicationOrder.right_monotone,ArithmeticTermNodesBounds.binary_sum.
Defined.
End ArithmeticWorkerBodyRankOneWeight.
