(** Bring an arbitrary priced input to one scratch cost table for this Walk.
    The identical numeric mass, input witness and input charge are preserved. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticWitnessAssignments ArithmeticCallSyntax.
From ObserverExpansion Require Export WalkCostGraft.
From ObserverExpansion Require WalkProgram CostGraft WalkCollect WalkSyntax.
From ManuscriptObserverWindow Require CostWindow.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation nilc:= (atom GEmpty).
Definition field V k:=Add(WalkCostGraft.space V)(CostWindow.width k).
Definition width V k:=Payment.width(field V k).
Lemma budget G V k:derives G(Le(CostWindow.width k)(width V k)).
Proof. eapply transitive;[apply ArithmeticDigitBounds.extend_left|];unfold width;apply transitive with(t:=registers(field V k));[|apply width_reg].
 eapply transitive;[apply successor_right,reflexive|apply reg]. Qed.
Theorem actual_walk G V H R W U K T a b q d ys es e p k
 (M:derives G(WalkProgram.model V R W H))(N:derives G(CostProgram.model U K))(target:derives G(CostProgram.model(width V k)T))
 (walk:derives G(ask H V(WalkProgram.row true a b q d nilc nilc ys es e)))
 (input:derives G(cost U K true q d p k)):
 derives G(bounded_weight(width V k)T q(CostGraft.witness ys e es)p(WalkCostGraft.cap k)).
Proof. eapply from_walk_at;[exact M|exact target|apply ArithmeticAdditionCancellation.extend_right|exact walk|].
 exact(CostWindow.same_cost _ _ _ _ _ _ true _ _ _ _ N target (budget G V k) input (reflexive _ _)). Qed.
Print Assumptions actual_walk.
