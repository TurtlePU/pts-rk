(** The fixed numeric widths of the ten scheduled deletion tables. Only
    parameter registers up to the middle digit at slot 30 occur here. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticSerializationBounds ArithmeticTermTowerBounds.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptRoundPropagation Require Room.
From ManuscriptDeletionAllocation Require Schedule.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation it := ArithmeticTermTowerBounds.iterate.
Local Abbreviation le G x y := (derives G (Le x y)).

Definition frame (p : env) := let mid := p 30 in
 And (Le (p 0) mid) (And (Le (it 112 (p 0)) (p 3))
 (And (Le (Room.raw mid) (p 12)) (And (Le (Room.six mid) (p 14))
 (And (Le (Room.marks mid) (p 16)) (And (Le (it 256 mid) (p 4))
 (And (Le (it 512 mid) (p 6)) (And (Le (it 768 mid) (p 8))
 (Le (ArithmeticSerializationBounds.limit (p 8)) (p 10))))))))).
Lemma bounded_frame p : bounded (frame p).
Proof. unfold frame; repeat first [apply bounded_and | apply bounded_le]. Qed.
Lemma frame_sub p f : subst_formula f (frame p) = frame (mapped (subst_term f) p).
Proof. unfold frame, Room.raw, Room.six, Room.marks; cbn [subst_formula];
 rewrite !ArithmeticTermTowerBounds.iterate_subst, ArithmeticSerializationBounds.limit_subst; reflexivity. Qed.
Lemma frame_ren p f : rename_formula f (frame p) = frame (mapped (rename_term f) p).
Proof. unfold frame, Room.raw, Room.six, Room.marks; cbn [rename_formula];
 rewrite !ArithmeticTermTowerBounds.iterate_rename, ArithmeticSerializationBounds.limit_rename; reflexivity. Qed.
Lemma prefix (p q : env) (same : forall i, i < 31 -> p i = q i) : frame p = frame q.
Proof. unfold frame; repeat rewrite same by lia; reflexivity. Qed.
Lemma installed (p : env) P K :
 frame (fun i => match i with 31 => P | 32 => K | _ => p i end) = frame p.
Proof. reflexivity. Qed.

Lemma serialization G b : le G (ArithmeticSerializationBounds.limit b) (it 256 b).
Proof.
 pose proof (ArithmeticTermTowerBounds.expression_bound (ArithmeticSerializationBounds.limit (Var 0))
   G (fun _ => b) b (fun _ => reflexive G b)) as bound.
 rewrite ArithmeticSerializationBounds.limit_subst in bound.
 eapply transitive; [exact bound|apply ArithmeticTermTowerBounds.height_monotone; abstract (vm_compute; lia)].
Qed.
Theorem scheduled G mid V H W R L K P a T (source : le G V mid) (parent : le G (it 112 V) W) :
 derives G (frame (Schedule.params mid V H W R L K P a T)).
Proof.
 unfold frame; repeat apply and_intro; first [exact source | exact parent | apply reflexive |
   exact (serialization G (it 768 mid))].
Qed.
Theorem widened G mid V H R L K P a T (source : le G V mid) :
 derives G (frame (Schedule.params mid V H (it 112 V) R L K P a T)).
Proof. apply scheduled; [exact source | apply reflexive]. Qed.
Print Assumptions scheduled.
Print Assumptions widened.
