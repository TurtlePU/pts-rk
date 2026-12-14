(** Pay the application adapter from the fixed source schedule. *)
From Stdlib Require Import Lia.
From ManuscriptFormationGraph Require CutFrames.
From ManuscriptCutScope Require Board Reserve.
From ManuscriptCutOffset Require Bank Price.
From ManuscriptFundedSource Require Fees.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticEquality ArithmeticOrderDeductions.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Definition application e:=And(Le(it 261(e 7))(e 0))(And(Le(Board.price(e 1))(e 7))
 (And(Le(Bank.images(e 1))(e 19))(And(Le(e 19)(e 7))(And(Le(Bank.receiver(e 1))(e 5))(Le(it 2(e 1))(e 7)))))).
Theorem paid G e (geometry:derives G(CutFrames.geometry e))(fees:derives G(Fees.conditions e)):
 derives G(application e).
Proof.
 pose(s:=and_left _ _ _ fees);pose(r:=and_left _ _ _(and_right _ _ _ fees)).
 pose(off:=and_right _ _ _(and_right _ _ _ fees)).
 pose(eq:=and_left _ _ _(and_right _ _ _ geometry)).
 assert(large:forall k,k<=1024->derives G(Le(it k(e 1))(e 7))).
 { intros k h;eapply transitive;[apply ArithmeticTermTowerBounds.height_monotone,h|exact s]. }
 assert(room:derives G(Le(e 7)(e 5)))by(exact(transitive _ _ _ _(ArithmeticTermTowerBounds.increasing 1024 G(e 7))r)).
 unfold application;repeat apply and_intro.
 - eapply right_equality;[apply ArithmeticEquality.symmetry;exact eq|].
   eapply transitive;[|exact r];apply ArithmeticTermTowerBounds.height_monotone;lia.
 - exact(Reserve.at_schedule _ _ _ s).
 - eapply right_equality;[apply ArithmeticEquality.symmetry;exact off|apply reflexive].
 - eapply left_equality;[apply ArithmeticEquality.symmetry;exact off|].
   eapply transitive;[apply Price.images|apply (large (Price.levels Bank.images));vm_compute;lia].
 - eapply transitive;[apply Price.scheduled|exact(transitive _ _ _ _ s room)].
 - apply large;lia.
Qed.
Print Assumptions paid.
