(** Derive the tag graph's cutoff and amount payments from the separate,
    physical raw edge. The finite receiver can be allocated before induction. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticOffsetShiftProgram ArithmeticTermTowerBounds ArithmeticFiniteSetActions
 ArithmeticSourceModelWitnesses ArithmeticAdditionCancellation.
From ManuscriptCutOffset Require Mixed Bank Price.
From ManuscriptFundedBoard Require Board.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptShiftNodes Require Space Edges.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation raw Q S:=(model Q S(Succ Q)).
Lemma from_edge G W Q S X K A L k d t u
 (graph:derives G(Edges.graph Q S X K))(room:le G(Space.width W Q)X)
 (small:le G A Q)(actual:derives G(Edges.edge A L k d t u)):Edges.table G W Q S X K k d.
Proof. exact(Edges.Table _ _ _ _ _ _ _ _ graph room
 (transitive _ _ _ _ (Workspace.field _ _ _ _ [k;d;t;u] 0 actual)small)
 (transitive _ _ _ _ (Workspace.field _ _ _ _ [k;d;t;u] 1 actual)small)). Qed.
Theorem copy G W Q S X K A L k d t u (bank:Edges.table G W Q S X K k d)
 (dst:derives G(raw Q S))(physical:derives G(Edges.graph Q S A L))(small:le G A Q)
 (actual:derives G(Edges.edge A L k d t u)):derives G(Edges.edge X K k d t u).
Proof.
 exact(Mixed.copy G Q S A L Q S X K k d t u dst physical dst(Edges.offset bank)(reflexive _ _)
  (transitive _ _ _ _ small(transitive _ _ _ _ (Space.raw_room _ W Q)(Edges.room bank)))actual).
Qed.
Lemma on_board G W cap:le G(Bank.images W)(Board.Q W cap).
Proof.
 eapply transitive;[apply Price.images|].
 eapply transitive;[|apply ArithmeticAdditionCancellation.extend_right].
 change(le G(ArithmeticTermTowerBounds.iterate(Price.levels Bank.images)W)(ArithmeticTermTowerBounds.iterate 2048 W)).
 apply ArithmeticTermTowerBounds.height_monotone;vm_compute;lia.
Qed.
Definition bill W Q:=ArithmeticFiniteSetActions.capacity(Succ(Space.width W Q)).
Definition stages:=ArithmeticTermTowerBounds.height(bill(Var 0)(Board.Q(Var 0)(Var 1))).
Eval vm_compute in (Space.levels,stages).
Lemma funded G W cap b (w:le G W b)(h:le G cap b):le G(bill W(Board.Q W cap))(ArithmeticTermTowerBounds.iterate stages b).
Proof. exact(ArithmeticTermTowerBounds.expression_bound (bill(Var 0)(Board.Q(Var 0)(Var 1)))G(fun i=>match i with 0=>W|_=>cap end)b
 ltac:(intros [|i];first[exact w|exact h])). Qed.
Theorem allocate G W Q S Z
 (use:forall J f,mv G J f->forall K,le J K(bill(rn f W)(rn f Q))->
   derives J(Edges.graph(rn f Q)(rn f S)(Space.width(rn f W)(rn f Q))K)->derives J(rename_formula f Z)):derives G Z.
Proof.
 pose(X:=Space.width W Q).
 eapply ex_elim;[exact(ArithmeticOffsetShiftProgram.exists_model G X S(Succ Q)(Succ X))|].
 match goal with |-derives (?A::?J) _=>exact(use _ Datatypes.S(ArithmeticSourceModelWitnesses.under_binder G A)(Var 0)
  (and_left _ _ _(here J A))(and_right _ _ _(here J A)))end.
Qed.
Print Assumptions from_edge.
Print Assumptions on_board.
Print Assumptions allocate.
