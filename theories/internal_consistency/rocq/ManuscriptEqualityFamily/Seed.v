(** Import measured premises with their actual keys. A physical equality
    child may instead spend its own key as height. *)
From Stdlib Require Import List Lia.
From ManuscriptEqualityFamily Require Walk.
From ManuscriptFormationDepth Require Recurrence.
From ManuscriptFormationGraph Require CutCollect CutState RuleGraph Children GraftBudget MeasuredRow.
From ManuscriptFormationHeight Require Depth DepthView Original.
From ManuscriptFormationOperator Require Carriers.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk Payment.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticModelCarrier ArithmeticAdditionCancellation
 ArithmeticDigitBounds ArithmeticCallBounds ArithmeticProductComparison ArithmeticMultiplicationLaws ArithmeticTowerFixedIteration.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation tree W R p j:=(fact R(Succ W)Tree[p;j]).
Definition parent a p q:=RuleGraph.digit RuleGraph.application_eq a[p;q].
Theorem height_room G a p q:le G(Walk.height 16(Add p q))(parent a p q).
Proof.
 pose(fee:=Recurrence.two G(RuleGraph.label RuleGraph.application_eq a)(RuleGraph.key RuleGraph.application_eq a)
  [p;q] 0 1 p q p q eq_refl eq_refl(reflexive _ _)(reflexive _ _)).
 eapply transitive;[|exact fee]. eapply left_equality;[apply ArithmeticEquality.symmetry,ArithmeticTowerFixedIteration.advance_add|].
 apply ArithmeticAdditionOrder.left_monotone,ArithmeticAdditionOrder.right_monotone.
 eapply left_equality with(s:=Mul(Succ Zero)q).
 - eapply ArithmeticEquality.transitivity;[apply ArithmeticMultiplicationLaws.commutative|apply ArithmeticMultiplicationLaws.one_right].
 - apply ArithmeticProductComparison.left_monotone;eapply transitive;[|apply ArithmeticAdditionCancellation.extend_right].
   apply successor_right,reflexive.
Qed.
Definition budget G e (bank:derives G(CutCollect.available e)):le G(e 8)(e 5):=
 and_left _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _ bank)))).
Theorem insert G W R e j p h cap (raw:derives G(model W R(Succ W)))(bank:derives G(CutCollect.available e))
 (space:le G W(e 7))(row:derives G(tree W R p j))(dep:derives G(Depth.tree(e 3)(e 4)p h))
 (paid:le G h cap)(fit:le G cap(e 8)):derives G(CutState.answer e j cap).
Proof.
 pose(width:=transitive _ _ _ _ space(ArithmeticTermTowerBounds.increasing 256 G(e 7))).
 pose(fund:=and_left _ _ _(and_right _ _ _(and_right _ _ _ bank))).
 pose(copy:=ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ (transitive _ _ _ _ width fund)raw(and_left _ _ _ bank)row).
 pose(key:=transitive _ _ _ _ (Payment.within _ _ _ _ _ 0 row)width).
 exact(CutState.put G e j cap p h(and_intro _ _ _ (GraftBudget.raw _ _ h _ key)(and_intro _ _ _ copy dep))paid
   (transitive _ _ _ _ fit(budget G e bank))).
Qed.
Theorem from_below G W R V H e j p cap t (raw:derives G(model W R(Succ W)))(dim:derives G(Depth.model V H))
 (bank:derives G(CutCollect.available e))(width:le G W(e 7))(depth_room:le G V(e 3))
 (row:derives G(tree W R p j))(dep:derives G(DepthView.below V H p cap))(paid:le G cap t)(fit:le G t(e 8)):
 derives G(CutState.answer e j t).
Proof.
 eapply(Children.open_below _ _ _ _ _ _ dep);intros J f h m lt ht;rewrite CutState.answer_ren.
 pose proof(m _ raw)as src;rewrite model_rename in src.
 pose proof(m _ dim)as old;rewrite Depth.model_ren in old.
 pose proof(m _ bank)as dst;rewrite CutCollect.available_ren in dst.
 pose proof(m _ row)as tree0;rewrite fact_rename in tree0.
 pose(here:=Carriers.height _ _ _ _ _ _ _ old(and_left _ _ _(and_right _ _ _ dst))(m _ depth_room)ht).
 exact(insert _ _ _ _ _ _ _ _ src dst(m _ width)tree0 here(transitive _ _ _ _ (ArithmeticCallBounds.forget_successor _ _ _ lt)(m _ paid))(m _ fit)).
Qed.
Theorem literal G W R e j p t (raw:derives G(model W R(Succ W)))(bank:derives G(CutCollect.available e))
 (width:le G W(e 7))(witness:derives G(tree W R p j))(paid:le G p t)(fit:le G t(e 8)):
 derives G(CutState.answer e j t).
Proof.
 pose(inc:=transitive _ _ _ _ (ArithmeticTermTowerBounds.monotone 256 _ _ _ width)(and_left _ _ _(and_right _ _ _(and_right _ _ _ bank)))).
 pose(v:=transitive _ _ _ _ inc(transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 256 G(e 5))
  (and_left _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _ bank)))))).
 exact(insert _ _ _ _ _ _ _ _ raw bank width witness(Original.from_tree _ _ _ _ _ _ _ raw
   (and_left _ _ _(and_right _ _ _ bank))v witness)paid fit).
Qed.
Print Assumptions height_room.
Print Assumptions from_below.
