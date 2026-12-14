(** Prepare the two raw substitutions on the first replay board. Keep the
    selected lookup and lifted body keys as parameters of the measured cut. *)
From Stdlib Require Import List Lia PeanoNat.
From ManuscriptMeasuredRebase Require Public Insertion Converted Splice Undo Endpoint.
From ManuscriptMeasuredRoot Require Intake Start.
From ManuscriptChangedDomain Require Newest.
From ManuscriptFundedBoard Require Board Three.
From ManuscriptStandaloneWeak Require Site.
From ManuscriptFormationGraph Require CutState.
From ManuscriptFormationHeight Require Depth.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticContextConstructors ArithmeticNumericConstructors
 ArithmeticScopeConstructors ArithmeticModelCarrier ArithmeticAdditionCancellation
 ArithmeticTermTowerBounds ArithmeticSuccessorDeductions.
Import ListNotations ArithmeticTreeCodes.ArithmeticTreeCodes StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions.

Local Abbreviation row W R op xs := (fact R (Succ W) op xs).
Local Abbreviation it := ArithmeticTermTowerBounds.iterate.
Local Abbreviation le G n m := (derives G (Le n m)).
Local Abbreviation slots := ManuscriptMeasuredRebase.Endpoint.slots.

Lemma board_room G W cap : le G (it 1024 W) (Board.Q W cap).
Proof.
  eapply transitive; [apply (ArithmeticTermTowerBounds.increasing 1024)|].
  apply ArithmeticAdditionCancellation.extend_right.
Qed.

Lemma depth_room G W cap :
 le G (Workspace.price W) (Start.raw_width W cap).
Proof.
  eapply transitive; [|apply board_room].
  apply ArithmeticTermTowerBounds.height_monotone; lia.
Qed.

Theorem from_tables G B R V H a d c h x t y u cap S T K
 (D : Public.inputs G B R V H a d c h x t y u)
 (tables : derives G (Public.first B cap S T K)) :
 Splice.site G (Public.Q B cap) S (Public.V' B cap) T (slots a x t y u).
Proof.
  destruct D as [site src dim dimfit fit eqn body height xs ts sx st].
  set (W := Workspace.price B).
  set (Q := Public.Q B cap).
  pose (dst := and_left _ _ _ tables).
  pose (md := and_left _ _ _ (and_right _ _ _ tables)).
  pose (room := board_room G W cap).
  pose (wq := transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 1024 G W) room).
  pose (copy := fun op fields => ArithmeticModelCarrier.original_fact G W Q R S op fields wq src dst).
  pose (syn := fun i => if Nat.ltb i 17 then a i else Zero).
  assert (small : Workspace.small G syn B).
  { intro i; unfold syn; destruct (Nat.ltb i 17) eqn:idx; [apply fit, Nat.ltb_lt, idx|apply zero]. }
  pose (z := ArithmeticNumericConstructors.zero G Q S dst
    (transitive _ _ _ _ (Workspace.pay G (invoke Natural[Zero;Zero]) syn B ltac:(vm_compute;lia) small) wq)).
  pose (fresh_scope := ArithmeticScopeConstructors.leaf G true Q S (Succ(a 2)) (nc 0) Zero dst z
    (ArithmeticSuccessorDeductions.successor_monotone _ _ _ (zero _ _))
    (transitive _ _ _ _ (Workspace.pay G (invoke Scope[Succ(Var 2);Newest.fresh]) syn B ltac:(vm_compute;lia) small) wq)).
  pose (ctx := ArithmeticContextConstructors.extension G Q S (a 2) (a 1) (a 4) dst
    (copy _ _ (Site.ctx site)) (copy _ _ (Site.sc site))
    (transitive _ _ _ _ (Workspace.pay G (invoke Context[Succ(Var 2);binary GExtend(Var 1)(Var 4)])
        syn B ltac:(vm_compute;lia) small) wq)).
  exact (Splice.Site G Q S (Public.V' B cap) T (slots a x t y u) dst md
    (copy _ _ (Site.ds site)) ctx fresh_scope (copy _ _ (Site.dd site))
    (Undo.named _ _ _ _ _ _ _ _ src dst room xs sx)
    (Undo.named _ _ _ _ _ _ _ _ src dst room ts st)).
Qed.

Definition data G (e a : env) x t y u cu hu p h :=
 Intake.data G (e 5) (e 6) (e 3) (e 4) (slots a x t y u)
   cu hu p h cu Intake.Origin.type_case (pair_term Newest.fresh (a 13)).

Theorem at_keys G (e a : env) x t y u cu hu p h
 (site : Splice.site G (e 5) (e 6) (e 3) (e 4) (slots a x t y u))
 (lookup : derives G (row (e 5) (e 6) Tree[cu;Converted.operand a]))
 (lookup_height : derives G (Depth.tree (e 3) (e 4) cu hu))
 (raised : derives G (CutState.stored e (Insertion.label a y u) p h)) :
 data G e a x t y u cu hu p h.
Proof.
  destruct site as [raw dim dn ctx sc ds sx st].
  pose (body := and_right _ _ _ raised).
  exact (Intake.Data G (e 5) (e 6) (e 3) (e 4) (slots a x t y u) cu hu p h cu
    Intake.Origin.type_case (pair_term Newest.fresh (a 13))
    raw dim lookup lookup lookup_height (and_left _ _ _ body) (and_right _ _ _ body)
    dn ctx sc ds sx st).
Qed.

Print Assumptions from_tables.
Print Assumptions at_keys.
