(** Two height increments suffice for the actual polynomial pair once the
    common height is positive.  At height one the extremal pair is 100. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticCallCongruence
 ArithmeticSuccessorDeductions ArithmeticPairSquaring ArithmeticStructuralCallBounds ArithmeticNumeralDeductions ArithmeticNumeralExponent.
From ManuscriptPassCertificateCost Require Double Physical.
From ManuscriptArithmeticDecoration Require Storage.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticTreeCodes.ArithmeticTreeCodes.
Local Abbreviation Q := Double.ceiling.
Local Abbreviation sq := ArithmeticPairSquaring.square.

Local Lemma numeral_pair G x y : derives G
 (Eq (pair_term (numeral x) (numeral y)) (numeral (32+(x+y)*(x+y)+x))).
Proof.
 unfold pair_term. eapply transitivity; [apply addition_left,addition_right,multiplication;
   apply ArithmeticNumeralDeductions.add|].
 eapply transitivity; [apply addition_left,addition_right,ArithmeticNumeralDeductions.multiply|].
 eapply transitivity; [apply addition_left,ArithmeticNumeralDeductions.add|apply ArithmeticNumeralDeductions.add].
Qed.

Local Lemma extremal : derives [] (All (Le
 (pair_term (Q (Succ (Var 0))) (Q (Succ (Var 0)))) (Q (Succ (Succ (Succ (Var 0))))))).
Proof.
 apply induct; [constructor| |].
 - assert (four : derives [] (Eq (Q (numeral 1)) (numeral 4))).
   { eapply transitivity; [apply exponential;exact (ArithmeticNumeralExponent.power 1 [])|
       exact (ArithmeticNumeralExponent.power 2 [])]. }
   eapply left_equality with (s:=numeral 100).
   + apply symmetry. eapply transitivity; [apply ArithmeticCallCongruence.pair_equal;exact four|
       exact (numeral_pair [] 4 4)].
   + eapply right_equality with (t:=numeral 256).
     * apply symmetry. eapply transitivity; [apply exponential;exact (ArithmeticNumeralExponent.power 3 [])|
         exact (ArithmeticNumeralExponent.power 8 [])].
     * apply ArithmeticNumeralDeductions.order;lia.
 - apply all_intro,imp_intro.
   eapply right_equality; [apply symmetry,Double.next|].
   eapply left_equality; [apply symmetry,ArithmeticCallCongruence.pair_equal;apply Double.next|].
   eapply transitive; [apply ArithmeticPairSquaring.pair|apply ArithmeticPairSquaring.monotone,here].
Qed.

Theorem cell G h x y (left : derives G (Le x (Q (Succ h))))
 (right : derives G (Le y (Q (Succ h)))) :
 derives G (Le (pair_term x y) (Q (Succ (Succ (Succ h))))).
Proof.
 eapply transitive; [apply ArithmeticStructuralCallBounds.pair_monotone;[exact left|exact right]|
   exact (all_elim G _ h (closed G _ extremal))].
Qed.

Lemma grow i j G d (ij:i<=j) :
 derives G (Le (Q (Storage.steps i d)) (Q (Storage.steps j d))).
Proof.
 apply Double.mono. revert i ij. induction j as [|j ih]; intros [|i] ij; try (exfalso;lia);
 try apply Physical.steps_grow. apply ArithmeticSuccessorDeductions.successor_monotone,ih;lia.
Qed.
Print Assumptions cell.
