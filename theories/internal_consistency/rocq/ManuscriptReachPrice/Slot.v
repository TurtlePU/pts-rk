(** Pay the concrete retained-binder operations in the supplied receivers.
    The same budget applies after opening either the Prepared bank or the
    widened source schedule. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticAdditionCancellation ArithmeticTermTowerBounds.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticTyping Require TypingProgram.
From ManuscriptRoundPropagation Require Room.
From ManuscriptDeletionWalk Require Rules.
From ManuscriptDeletionConversion Require Bank.
From ManuscriptDeletionJoint Require Six.
From ManuscriptCompactBinder Require Charge.
From ManuscriptCompactHit Require Prepared.
From ManuscriptReachPrice Require Guard LambdaStep Geometry.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation it := ArithmeticTermTowerBounds.iterate.
Local Abbreviation le G x y := (derives G (Le x y)).
Definition rooms (p : env) := And (Le (p 0) (p 30))
 (And (Le (Room.raw (p 30)) (p 12))
 (And (Le (Room.six (p 30)) (p 14)) (Le (Room.marks (p 30)) (p 16)))).
Local Ltac part h := first [exact h | exact (and_left _ _ _ h) |
 let rest := constr:(and_right _ _ _ h) in part rest].
Lemma from_frame G p (frame : derives G (Geometry.frame p)) : derives G (rooms p).
Proof. unfold rooms; repeat apply and_intro; part frame. Qed.
Lemma from_prepared G p next (tables : Prepared.bank G p next) : derives G (rooms p).
Proof.
 pose (fee := Prepared.fees _ _ _ tables).
 pose (banks := and_right _ _ _ (Prepared.widths _ _ _ tables)).
 unfold rooms; repeat apply and_intro; first [part fee | part banks].
Qed.
Definition bill (p w : env) := Guard.price (p 30) (Succ (w 2)).
Theorem receivers G (p a w : env) (sizes : derives G (rooms p))
 (guard : derives G (Guard.state (p 30) (w 2) (Rules.coords TypingProgram.intro_lam a 0) w)) :
 (le G (it 512 (bill p w)) (p 12) * le G (it 512 (bill p w)) (p 14) *
  le G (it 30 (bill p w)) (p 16))%type.
Proof.
 pose (count := LambdaStep.body_count _ _ _ _ guard).
 pose (visit := transitive _ _ _ _
   (ArithmeticAdditionCancellation.extend_right G (Succ (w 2)) (a 8)) count).
 pose (depth := transitive _ _ _ _ visit (ArithmeticTermTowerBounds.increasing 108 G (p 30))).
 destruct (Charge.at_slot G (p 30) (Guard.seed (p 30)) (Succ (w 2))
   (ArithmeticTermTowerBounds.height_monotone 108 688 ltac:(lia) G (p 30)) depth) as [[r s] l].
 split; [split |]; eapply transitive; [exact r | part sizes | exact s | part sizes | exact l | part sizes].
Qed.
Print Assumptions from_prepared.
Print Assumptions receivers.
