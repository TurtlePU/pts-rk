(** Pay the rule-11 board from the physical source width. Even the shortest
    accepted original Binary row leaves three formation blocks before the
    common comparison checker. *)
From Stdlib Require Import List Lia.
From ManuscriptFullCutFunding Require Hardware Price.
From ManuscriptHeightEquality Require TraceEntry Formation.
From ManuscriptUntaggedEquality Require PriorOccurrence.
From ManuscriptFormationOperator Require Staged.
From ManuscriptWeakPrice Require Splits.
From ManuscriptFundedBoard Require Board.
From ManuscriptArithmeticPass Require Workspace.
From SourceInduction Require SourceLengths.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticBinaryLength ArithmeticTowerFixedIteration ArithmeticSourceWindowBudget
 ArithmeticTermTowerBounds ArithmeticAdditionCancellation ArithmeticDigitBounds.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Theorem source G (t:env)(entry:derives G(TraceEntry.entry t)):le G(it 2442(t 20))(t 0).
Proof.
 pose(frame:=and_left _ _ _ entry). pose(old:=and_left _ _ _ frame).
 pose(root:=and_left _ _ _(and_right _ _ _ frame)). pose(fields:=and_right _ _ _(and_right _ _ _ frame)).
 pose(seg:=and_left _ _ _ fields). pose(digits:=and_right _ _ _ fields).
 pose(length:=and_left _ _ _(ArithmeticBinaryLength.binary_lower _ _ _ _ _ _ old(and_left _ _ _ root))).
 assert(three:le G(Succ(Succ(Succ Zero)))(t 10)).
 { eapply transitive;[|exact length]. do 3 apply ArithmeticSuccessorDeductions.successor_monotone;apply zero. }
 assert(stop:le G(Formation.stop t)(t 11)).
 { eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|].
   exact(PriorOccurrence.inside _ (TraceEntry.initial t) Zero frame(zero _ _)). }
 pose(initial:=and_left _ _ _(and_right _ _ _ digits)).
 eapply transitive;[exact(ArithmeticTermTowerBounds.monotone 2442 _ _ _ initial)|].
 eapply(ArithmeticSourceWindowBudget.repeated 2442 _ _ _ _ _ _ _ _ _ seg);[|exact stop|exact(and_left _ _ _ digits)|exact(and_left _ _ _(and_right _ _ _(and_right _ _ _ entry)))].
 eapply transitive;[|exact(Splits.blocks 3 G(t 15)Zero(t 10)three)].
 apply Splits.advance_mono,ArithmeticAdditionCancellation.extend_right.
Qed.
Theorem board G (t:env)c (entry:derives G(TraceEntry.entry t))(fit:le G c(t 20))(cap:le G c(t 8)):
 derives G(Hardware.room t(t 20)c(t 0)).
Proof.
 pose(W:=t 20).
 pose(paid:=transitive _ _ _ _ (ManuscriptFullCutFunding.Price.priced G W c W(reflexive _ _)fit)
   (transitive _ _ _ _ (ArithmeticTermTowerBounds.height_monotone _ _ ManuscriptFullCutFunding.Price.computed G W)(source _ _ entry))).
 assert(depth:le G(Board.V W c)(t 0)).
 { eapply transitive;[apply Staged.store_floor|];eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact paid]. }
 pose(q:=transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 256 G(Board.Q W c))depth).
 assert(full:le G(Hardware.width W c)(t 0)).
 { eapply transitive;[apply Staged.store_floor|];eapply transitive;[|exact paid].
   do 3(eapply transitive;[apply ArithmeticDigitBounds.extend_left|]);apply reflexive. }
 assert(dim:le G(Workspace.price(t 0))(t 18)).
 { let rec part h:=first[exact h|let r:=constr:(and_right _ _ _ h)in part r]in part entry. }
 exact(and_intro _ _ _ (reflexive _ _)(and_intro _ _ _
   (transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 2442 G W)(source _ _ entry))
   (and_intro _ _ _ q(and_intro _ _ _ (transitive _ _ _ _ (ArithmeticTermTowerBounds.monotone 256 _ _ _ q)dim)
   (and_intro _ _ _ full(and_intro _ _ _ cap paid)))))).
Qed.
Print Assumptions source.
Print Assumptions board.
