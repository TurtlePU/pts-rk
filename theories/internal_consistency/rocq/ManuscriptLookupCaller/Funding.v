(** Extract the row for this subtree from the physical binary trace and the
    final source digit from that trace's scheduled segment. *)
From Stdlib Require Import List.
From SourceInduction Require Assembler PacketSchedule SourceLengths.
From ManuscriptHeightEquality Require TraceEntry Formation.
From ManuscriptSourceDescendants Require Binary.
From ManuscriptUntaggedEquality Require PriorOccurrence.
From ManuscriptArithmeticElaboration Require PhysicalOccurrence.
From ManuscriptObservationCost Require Import Payment BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticSourceModelWitnesses ArithmeticTowerRowSyntax ArithmeticAdditionCancellation.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn := rename_term.
Local Abbreviation rr W R := (fact R (Succ W)).
Definition schedule (e : env) i := nth i [e 20;e 21;e 11;e 12;e 13;e 14;e 15;e 16] Zero.

Record ready G e c bin len : Type := {
 original : derives G (model (e 20) (e 21) (Succ (e 20)));
 segment : derives G (PacketSchedule.frame (schedule e));
 request : derives G (PacketSchedule.request 814 (schedule e) c bin len (Formation.stop e) (e 0));
 within : derives G (Le (e 0) (e 12))
}.
Arguments original {_ _ _ _ _} _.
Arguments segment {_ _ _ _ _} _.
Arguments request {_ _ _ _ _} _.
Arguments within {_ _ _ _ _} _.

Lemma from_bits G e c bin len (entry : derives G (TraceEntry.entry e))
 (bits : derives G (rr (e 20) (e 21) Binary [c;bin;len])) (length : derives G (Le len (e 10))) :
 ready G e c bin len.
Proof.
  pose (frame := and_left _ _ _ entry).
  pose (fields := and_right _ _ _ (and_right _ _ _ frame)).
  pose (start := and_right _ _ _ fields).
  pose (tower := and_left _ _ _ fields).
  pose (mark := and_left _ _ _ (and_right _ _ _ (and_right _ _ _ entry))).
  assert (room : derives G (Le (Formation.stop e) (e 11))).
  { eapply transitive; [apply ArithmeticAdditionCancellation.extend_right|].
    exact (PriorOccurrence.inside _ (TraceEntry.initial e) Zero frame (zero _ _)). }
  pose (digit := ArithmeticTowerRowSyntax.segment_node _ _ _ _ _ _ tower room).
  constructor.
  - exact (and_left _ _ _ frame).
  - exact (and_intro _ _ _ tower (and_intro _ _ _ (and_left _ _ _ start)
     (and_left _ _ _ (and_right _ _ _ start)))).
  - exact (and_intro _ _ _ bits (and_intro _ _ _ (SourceLengths.index_mono 814 G (e 15) len (e 10) length)
     (and_intro _ _ _ room mark))).
  - exact (and_left _ _ _ (ArithmeticTowerRowSyntax.node_value _ _ _ _ _ _ digit mark)).
Qed.

Theorem from_occurrence G e c j Z (entry : derives G (TraceEntry.entry e))
 (tree : derives G (rr (e 20) (e 21) Tree [c;j]))
 (site : derives G (PhysicalOccurrence.occurs (e 20) (e 8) c))
 (use : forall J f, mv G J f -> forall bin len, ready J (act f e) (rn f c) bin len ->
   derives J (rename_formula f Z)) : derives G Z.
Proof.
  pose (frame := and_left _ _ _ entry).
  pose (point := and_left _ _ _ (and_right _ _ _ frame)).
  pose (bits := Binary.from_occurrence G (e 20) (e 21) (e 8) (e 7) (e 10) c
    (and_left _ _ _ frame) (and_left _ _ _ point) (Payment.within _ _ _ _ _ 0 tree) site).
  eapply ArithmeticBoundedQuantifierBlocks.eliminate; [|exact bits].
  match goal with |-derives (?F::?C) _ => pose (m:=ArithmeticSourceModelWitnesses.under_block 2 G (e 20) F);
    pose (row:=and_left _ _ _ (here C F)); pose (length:=and_right _ _ _ (here C F)) end.
  pose proof (m _ entry) as moved. rewrite TraceEntry.entry_ren in moved.
  exact (use _ _ m (Var 1) (Var 0) (from_bits _ _ _ _ _ moved row length)).
Qed.
Print Assumptions from_occurrence.
