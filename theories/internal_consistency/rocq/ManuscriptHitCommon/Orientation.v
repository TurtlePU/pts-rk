(** Reverse the processed operand's signed edge before substituting it
    into the caller's family. The fee depends only on the source widths. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticSourceModelWitnesses ArithmeticTermTowerBounds.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptPassPreservation Require EquationStorage.
From ManuscriptArithmeticEquations Require EquationProgram.
From ManuscriptReachSetup Require Models.
From ManuscriptHitCommon Require Receiver Edge.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn := rename_term.
Lemma reversed G W R V H L K U P S N z n l r e (src:Models.models G W R V H L K)
 (dst:Receiver.worlds G U P S N)(inc:Receiver.covers G W V L z)
 (room:derives G(Le(Workspace.price z)U))(tr:derives G(Edge.tree V H n e l r)):
 derives G(Edge.tree U S n (unary ESym e) r l).
Proof.
 pose(a:=RoundLogic.fields[n;e;l;r](fun _=>Zero)).
 assert(small:Workspace.small G a z).
 { intros [|[|[|[|i]]]];unfold a;cbn [RoundLogic.fields];try apply zero.
   all:
   eapply transitive;[|exact(Receiver.typing_width inc)].
   all:
   first[exact(Workspace.field _ _ _ _ _ 0 tr)|exact(Workspace.field _ _ _ _ _ 1 tr)|
         exact(Workspace.field _ _ _ _ _ 2 tr)|exact(Workspace.field _ _ _ _ _ 3 tr)]. }
 pose(fits:=Receiver.larger _ _ _ _ _ _ inc
   (transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 256 G z)room)).
 pose(old:=Receiver.six_row _ _ _ _ _ _ _ _ _ _ _ _ _ src dst fits tr).
 exact(fst(EquationStorage.store G U P (Succ U) S z EquationProgram.sym a
   (Models.six dst)small room(and_intro _ _ _ old(eq_reflexivity _ _))(eq_reflexivity _ _))).
Qed.
Theorem reverse G W R V H L K U P S N z n s t (src:Models.models G W R V H L K)
 (dst:Receiver.worlds G U P S N)(inc:Receiver.covers G W V L z)
 (room:derives G(Le(Workspace.price z)U))(got:derives G(Edge.path V H n s t)):
 derives G(Edge.path U S n t s).
Proof.
 eapply(Edge.read _ _ _ _ _ _ _ got);intros J f m l r e left right tr;rewrite Edge.path_ren.
 pose(sd:=Models.move _ _ _ _ _ _ _ _ _ m src);pose(td:=Models.move _ _ _ _ _ _ _ _ _ m dst).
 pose(si:=Receiver.move _ _ _ _ _ _ _ m inc).
 pose proof(m _ room)as fee;unfold Workspace.price in fee;cbn [rename_formula]in fee;
 rewrite ArithmeticTermTowerBounds.iterate_rename in fee.
 pose(fits:=Receiver.larger _ _ _ _ _ _ si
   (transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 256 J (rn f z))fee)).
 exact(Edge.put J _ _ _ _ _ r l (unary ESym e)
   (Receiver.six_row _ _ _ _ _ _ _ _ _ _ _ _ _ sd td fits right)
   (Receiver.six_row _ _ _ _ _ _ _ _ _ _ _ _ _ sd td fits left)
   (reversed _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ sd td si fee tr)).
Qed.
Print Assumptions reverse.
