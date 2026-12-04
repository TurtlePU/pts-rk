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
From ManuscriptChangedDomain Require Import Height.
Definition window r ps:=let m:=pair_term r(codes ps) in Add m m.
Theorem funds G r ps i k p q hd hb (a:nth_error ps i=Some p)(b:nth_error ps k=Some q)
 (dec:le G hd p)(body:le G hb q):(le G(insert hd hb)(window r ps)*le G(variable hd p)(window r ps)*le G(cut hd p hb)(window r ps))%type.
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

 assert(within:le G u(window r ps)).
 { eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound|apply ArithmeticAdditionCancellation.extend_right]. }
 exact((transitive _ _ _ _ sub within,transitive _ _ _ _
   (transitive _ _ _ _ (ArithmeticDigitBounds.extend_left G(numeral 2)(variable hd p))op)within),
   ArithmeticAdditionOrder.monotone G _ _ _ _ base fee).
Qed.
Theorem charge G r ps i k p q hd hb (a:nth_error ps i=Some p)(b:nth_error ps k=Some q)
 (dec:le G hd p)(body:le G hb q):le G(cut hd p hb)(window r ps).
Proof. exact(snd(funds _ _ _ _ _ _ _ _ _ a b dec body)). Qed.
Theorem wrap G j r ps:le G(Walk.height 4(window r ps))(pair_term j(pair_term r(codes ps))).
Proof.
 set(u:=codes ps);set(m:=pair_term r u).
 pose(four:=transitive _ _ _ _ (ArithmeticTreeDeductions.numeral_order 4 32 ltac:(lia) G)(ArithmeticPairDeductions.tag_bound G r u)).
 eapply transitive;[|apply Margin.square_right,reflexive].
 eapply transitive;[|apply Recurrence.triple;eapply transitive;[exact(ArithmeticTreeDeductions.numeral_order 3 32 ltac:(lia) G)|apply ArithmeticPairDeductions.tag_bound]].
 eapply left_equality;[apply ArithmeticEquality.symmetry;exact(ArithmeticTowerFixedIteration.advance_add 4 G(window r ps))|].
 apply ArithmeticAdditionOrder.monotone;[apply reflexive|exact four].
Qed.
Theorem slot G r ps i c (at_i:nth_error ps i=Some c):le G c(window r ps).
Proof.
 eapply transitive;[|apply ArithmeticAdditionCancellation.extend_right].
 eapply transitive;[|apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound].
 eapply transitive;[|exact(Margin.list_margin G ps i c at_i)].
 apply ArithmeticDigitBounds.extend_left.
Qed.
Print Assumptions charge.
Print Assumptions wrap.
