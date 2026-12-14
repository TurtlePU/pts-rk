(** Three physical serialization bits pay for the receiving board.
    The index is the existing 814 positions per bit, measured from start. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticFiniteSetActions
 ArithmeticBoundedDigits ArithmeticTowerSyntax ArithmeticTowerFixedIteration ArithmeticSourceWindowBudget ArithmeticAdditionOrder ArithmeticSuccessorDeductions.
From SourceInduction Require SourceLengths.
From ManuscriptFundedBoard Require Board.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation pos:=(SourceLengths.index 814).
Local Abbreviation digit:=ArithmeticBoundedDigits.digitF.
Definition cost W c:=ArithmeticFiniteSetActions.capacity(Succ(Board.V W c)).
Definition inputs (W c:term) (i:nat):=match i with 0=>W|_=>c end.
Lemma storage G W c B (w:derives G(Le W B))(cap:derives G(Le c B)):derives G(Le(cost W c)(it 2311 B)).
Proof.
 assert(fit:forall i,derives G(Le(inputs W c i)B))by(intros [|i];first[exact w|exact cap]).
 exact(ArithmeticTermTowerBounds.expression_bound (cost(Var 0)(Var 1))G(inputs W c)B fit).
Qed.
Local Lemma advance_mono k G a b (le:derives G(Le a b)):derives G(Le(ArithmeticTowerFixedIteration.advance k a)(ArithmeticTowerFixedIteration.advance k b)).
Proof. induction k;[exact le|apply ArithmeticSuccessorDeductions.successor_monotone,IHk]. Qed.
Theorem at_three G h M b T start li lj x y W c
 (Sg:derives G(ArithmeticTowerSyntax.segment h M b T))
 (gap:derives G(Le(Succ(Succ(Succ li)))lj))(last:derives G(Le(pos start lj)h))
 (child:derives G(digit T b(pos start li)x))(parent:derives G(digit T b(pos start lj)y))
 (wire:derives G(Le W x))(cap:derives G(Le c x)):derives G(Le(cost W c)y).
Proof.
 pose(f:=fun p q (r:derives G(Le(Succ p)q))=>SourceLengths.block_room 814 G start p q r).
 assert(l:derives G(Le(ArithmeticTowerFixedIteration.advance 2442(pos start li))(pos start lj))).
 { change (ArithmeticTowerFixedIteration.advance 2442(pos start li)) with
    (ArithmeticTowerFixedIteration.advance 814(ArithmeticTowerFixedIteration.advance 814(ArithmeticTowerFixedIteration.advance 814(pos start li)))).
   eapply transitive;[|exact(f _ _ gap)].
   eapply transitive;[|apply advance_mono;exact(f _ _ (reflexive G(Succ(Succ li))))].
   do 2 apply advance_mono;exact(f _ _ (reflexive G(Succ li))). }
 eapply transitive;[exact(storage G W c x wire cap)|].
 eapply (transitive G _ (it 2442 x) _);[apply ArithmeticTermTowerBounds.height_monotone;lia|exact(ArithmeticSourceWindowBudget.repeated 2442 G h M b T _ _ x y Sg l last child parent)].
Qed.
Print Assumptions storage.
Print Assumptions at_three.
