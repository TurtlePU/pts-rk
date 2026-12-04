(** Two independently paid premises suffice for a cut or a changed binder.
    The parent already contains both physical children. *)
From Stdlib Require Import List Lia Arith.PeanoNat.
From ManuscriptFormationDepth Require Import Margin.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticTreeDeductions ArithmeticPairDeductions ArithmeticCallBounds
 ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticProductComparison ArithmeticDigitBounds ArithmeticMultiplicationLaws.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality.
Definition fee a b:=Add(Add a(Mul(Add(numeral 2)a)b))(numeral 16).
Lemma triple G z (three:derives G(Le(numeral 3)z)):derives G(Le(Add(Add z z)z)(square z)).
Proof.
 eapply transitive;[|apply ArithmeticProductComparison.monotone;[apply reflexive|exact three]].
 eapply left_equality;[|apply reflexive].
 eapply ArithmeticEquality.transitivity;[apply arithmetic,multiplication_successor|].
 apply addition_left;eapply ArithmeticEquality.transitivity;[apply arithmetic,multiplication_successor|].
 apply addition_left,ArithmeticMultiplicationLaws.one_right.
Qed.
Theorem two G j r ps i k p q a b (P:nth_error ps i=Some p)(Q:nth_error ps k=Some q)
 (A:derives G(Le a p))(B:derives G(Le b q)):
 derives G(Le(fee a b)(pair_term j(pair_term r(codes ps)))).
Proof.
 pose(l:=codes ps);pose(mid:=pair_term r l).
 assert(A0:derives G(Le(Add(numeral 2)a)l)).
 { eapply transitive;[|exact(list_margin _ _ _ _ P)]. apply ArithmeticAdditionOrder.monotone;
   [apply ArithmeticTreeDeductions.numeral_order;lia|exact A]. }
 assert(B0:derives G(Le b l)).
 { eapply transitive;[exact B|]. eapply transitive;[apply ArithmeticDigitBounds.extend_left|exact(list_margin _ _ _ _ Q)]. }
 assert(rate:derives G(Le(Mul(Add(numeral 2)a)b)mid)).
 { eapply transitive;[apply ArithmeticProductComparison.monotone;[exact A0|exact B0]|apply square_right,reflexive]. }
 assert(base:derives G(Le a mid)).
 { eapply transitive;[apply ArithmeticDigitBounds.extend_left|].
   eapply transitive;[exact A0|apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound]. }
 assert(const:forall n,n<=32->derives G(Le(numeral n)mid)).
 { intros n h;eapply transitive;[apply ArithmeticTreeDeductions.numeral_order,h|apply ArithmeticPairDeductions.tag_bound]. }
 eapply transitive;[|apply square_right,reflexive]. eapply transitive;[|apply triple,const;lia].
 apply ArithmeticAdditionOrder.monotone;[apply ArithmeticAdditionOrder.monotone;assumption|apply const;lia].
Qed.
Print Assumptions two.
