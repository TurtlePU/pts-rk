(** Prepare the actual named image from a scoped original typing. Both raw
    scopes are obtained from the physical tree in the funded phase table. *)
From Stdlib Require Import List.
From SourceInduction Require OriginalPackets.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptStandaloneWeak Require Input Site Lookup Scopes.
From ManuscriptShiftPrepare Require Entrance.
From ManuscriptFormationHeight Require Depth.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation U:=(unary TSort).
Local Abbreviation row q R op xs:=(fact R(Succ q)op xs).

Theorem at_shift G q R V H a X Y u Z (b:=Lookup.at_sort a X u)
 (D:Input.source G q R V H b)(raw:derives G(model q R(Succ q)))(dim:derives G(Depth.model V H))
 (shifted:derives G(row q R Shift[Zero;X;Y]))(use:Entrance.use G q V H b Y Z):derives G Z.
Proof.
 eapply(OriginalPackets.at_model G(Workspace.price q));intros J f S m sb dst.
 pose proof(m _ raw)as src;rewrite model_rename in src.
 pose proof(m _ dim)as ht;rewrite Depth.model_ren in ht.
 pose proof(m _ shifted)as sh;rewrite fact_rename in sh.
 pose(E:=Input.move _ _ _ _ _ _ _ _ m D).
 pose(sc:=Scopes.from_tree _ _ _ _ _ _ _ _ _ _ src dst(Input.chosen E)(Input.number E)).
 eapply(Entrance.install J _ _ _ _ S(act f b)(rn f Y)(rn f u) _ eq_refl E src ht dst
   (and_left _ _ _ sc)sh(Entrance.next _ _ _ _ _ _ _ _ _ m use)).
Qed.
Print Assumptions at_shift.
