(** Pay both passes, the newest-variable conversion, and the final four
    classifier steps from the literal domain and body slots. *)
From Stdlib Require Import List Lia.
From ManuscriptFormationDepth Require Margin Recurrence.
From ManuscriptFormationGraph Require CutCredit.
From ManuscriptEqualityFamily Require Walk.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticAdditionOrder ArithmeticAdditionAssociativity
 ArithmeticPairDeductions ArithmeticProductComparison ArithmeticCallBounds ArithmeticAdditionCancellation
 ArithmeticDigitBounds ArithmeticTowerFixedIteration ArithmeticSuccessorDeductions ArithmeticTreeDeductions.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation le G n m:=(derives G(Le n m)).
Definition insert hd hb:=Add(Succ hd)hb.
Definition variable hd p:=Succ(Succ(insert hd p)).
Definition cut hd p hb:=CutCredit.cut(Succ hd)(variable hd p)(insert hd hb).
Definition final hd p hb:=Walk.height 4(cut hd p hb).
Lemma doubled G ps i p (slot:nth_error ps i=Some p):le G(Add(numeral 32)(Add p p))(codes ps).
Proof.
 revert i p slot;induction ps as [|x xs ih];intros [|i] p slot;try discriminate.
 - injection slot as <-. cbn[codes];unfold pair_term.
   eapply right_equality;[apply ArithmeticEquality.symmetry,ArithmeticAdditionAssociativity.associative|].
   apply ArithmeticAdditionOrder.right_monotone,ArithmeticAdditionOrder.left_monotone.
   eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticPairDeductions.square_lower].
 - eapply transitive;[exact(ih _ _ slot)|apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound].
Qed.
Lemma both G ps i k p q (a:nth_error ps i=Some p)(b:nth_error ps k=Some q):le G(Add(numeral 32)(Add p q))(codes ps).
Proof.
 eapply or_elim;[exact(ArithmeticDiscreteOrder.compare G p q)| |].
 - eapply transitive;[apply ArithmeticAdditionOrder.right_monotone,ArithmeticAdditionOrder.left_monotone,here|apply doubled with(i:=k);exact b].
 - eapply transitive;[apply ArithmeticAdditionOrder.right_monotone,ArithmeticAdditionOrder.right_monotone,ArithmeticCallBounds.forget_successor,here|apply doubled with(i:=i);exact a].
Qed.
Lemma padding G i u (n:i<=32):le G(Walk.height i u)(Add(numeral 32)u).
Proof.
 eapply left_equality;[apply ArithmeticEquality.symmetry;exact(ArithmeticTowerFixedIteration.advance_add i G u)|].
 eapply left_equality;[apply ArithmeticAdditionOrder.commutative|].
 apply ArithmeticAdditionOrder.left_monotone,ArithmeticTreeDeductions.numeral_order,n.
Qed.
Lemma raised G hd hb p q (a:le G hd p)(b:le G hb q):le G(insert hd hb)(Succ(Add p q)).
Proof. eapply left_equality;[apply ArithmeticEquality.symmetry,ArithmeticSuccessorDeductions.left_successor|].
 apply ArithmeticSuccessorDeductions.successor_monotone,ArithmeticAdditionOrder.monotone;assumption. Qed.
Theorem parent G j r ps i k p q hd hb (a:nth_error ps i=Some p)(b:nth_error ps k=Some q)
 (dec:le G hd p)(body:le G hb q):le G(final hd p hb)(pair_term j(pair_term r(codes ps))).
Proof.
 set(u:=codes ps);set(m:=pair_term r u).
 assert(decl:le G(Succ hd)u).
 { eapply transitive;[apply ArithmeticSuccessorDeductions.successor_monotone;exact dec|].
   eapply transitive;[apply(padding G 1 p);lia|exact(Margin.list_margin G ps i p a)]. }
 assert(op:le G(Add(numeral 2)(variable hd p))u).
 { eapply left_equality;[exact(ArithmeticAdditionOrder.commutative G(variable hd p)(numeral 2))|].
   eapply left_equality;[exact(ArithmeticTowerFixedIteration.advance_add 2 G(variable hd p))|].
   eapply transitive;[do 4 apply ArithmeticSuccessorDeductions.successor_monotone;exact(raised _ _ _ _ _ dec(reflexive _ _))|].
   eapply transitive;[apply(padding G 5(Add p p));lia|exact(doubled G ps i p a)]. }
 assert(sub:le G(insert hd hb)u).
 { eapply transitive;[exact(raised G _ _ _ _ dec body)|].
   eapply transitive;[apply(padding G 1(Add p q));lia|exact(both G ps i k p q a b)]. }
 pose(fee:=transitive _ _ _ _ (ArithmeticProductComparison.monotone G _ _ _ _ op sub)(Margin.square_right G u r u(reflexive _ _))).
 pose(base:=transitive _ _ _ _ decl(ArithmeticCallBounds.forget_successor _ _ _(ArithmeticPairDeductions.right_bound G r u))).
 pose(four:=transitive _ _ _ _ (ArithmeticTreeDeductions.numeral_order 4 32 ltac:(lia) G)(ArithmeticPairDeductions.tag_bound G r u)).
 eapply transitive;[|apply Margin.square_right,reflexive].
 eapply transitive;[|apply Recurrence.triple;eapply transitive;[exact(ArithmeticTreeDeductions.numeral_order 3 32 ltac:(lia) G)|apply ArithmeticPairDeductions.tag_bound]].
 eapply left_equality;[apply ArithmeticEquality.symmetry;exact(ArithmeticTowerFixedIteration.advance_add 4 G(cut hd p hb))|].
 apply ArithmeticAdditionOrder.monotone;[apply ArithmeticAdditionOrder.monotone;[exact base|exact fee]|exact four].
Qed.
Print Assumptions parent.
