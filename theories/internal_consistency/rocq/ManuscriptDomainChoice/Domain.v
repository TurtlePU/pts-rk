(** Select the tag of the literal declaration proof on the existing trace. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticModelCarrier ArithmeticTypedSourceTreeViews
 ArithmeticArgumentPruning.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticDecoration Require TagInduction TagPackets.
From ManuscriptFormationHeight Require Original Depth DepthView.
From ManuscriptFormationGraph Require RuleGraph.
From ManuscriptHeightEquality Require Formation TraceEntry Resources.
From ManuscriptFormedBinder Require Agreement FormationChoice.
From ManuscriptLookupPhysical Require Physical.
From ManuscriptSourceTyping Require Faithful.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn := rename_term.
Local Abbreviation row W R := (fact R (Succ W)).
Local Abbreviation sort := (unary TSort).

Definition rows (t : env) tags d C T rank c full mask grade :=
 And (Faithful.formed (t 0) (t 1) tags d C T rank c full mask grade)
     (And (Depth.tree (t 18) (t 19) c c) (Le c (t 8))).

Definition ready G t tags d C T rank c full mask grade
 (r : derives G (rows t tags d C T rank c full mask grade)) :
 derives G (TagPackets.ready_formula (t 0) tags c full mask) :=
 and_right _ _ _ (and_right _ _ _ (and_left _ _ _ r)).

Definition selection G t tags d C T rank c full mask grade
 (r : derives G (rows t tags d C T rank c full mask grade)) :
 FormationChoice.selected G t tags d C T full grade :=
 FormationChoice.Select G t tags d C T full grade c rank mask c
   (and_left _ _ _ r) (and_left _ _ _ (and_right _ _ _ r)) (and_right _ _ _ (and_right _ _ _ r)).

Definition use G t tags d C T rank c grade Z :=
 forall J f, mv G J f -> forall full mask,
   derives J (rows (act f t) (rn f tags) (rn f d) (rn f C) (rn f T)
     (rn f rank) (rn f c) full mask (rn f grade)) -> derives J (rename_formula f Z).

Theorem from_tree G t tags d C T rank c grade Z
 (world : Agreement.trace G t tags)
 (child : derives G (row (t 20) (t 21) Tree [c;tj d C T (sort rank)]))
 (number : derives G (row (t 20) (t 21) Natural [rank;grade]))
 (price : derives G (Le c (t 8)))
 (next : use G t tags d C T rank c grade Z) : derives G Z.
Proof.
  pose (entry := Agreement.entry _ _ _ world).
  pose (first := and_left _ _ _ entry).
  pose (banks := and_left _ _ _ (and_right _ _ _ entry)).
  pose (digit := and_left _ _ _ (and_right _ _ _ (and_right _ _ _ entry))).
  pose (inc := Formation.original_width G (TraceEntry.initial t) (t 0) first digit).
  pose (src := and_left _ _ _ first). pose (dst := Resources.original _ _ banks).
  pose (copy := fun op xs => ArithmeticModelCarrier.original_fact G (t 20) (t 0)
    (t 21) (t 1) op xs inc src dst).
  pose (tree := copy _ _ child). pose (rank_row := copy _ _ number).
  assert (room : derives G (Le (Workspace.price (t 0)) (t 18))).
  { do 7 eapply and_right; exact entry. }
  pose (height := Original.from_tree _ _ _ _ _ _ _ dst (Resources.depth _ _ banks) room tree).
  pose (tag := TagInduction.typing G (t 0) (t 1) tags c d C T (sort rank)
    dst (Agreement.tagger _ _ _ world) tree).
  eapply (TagPackets.open_packet _ _ _ _ _ tag). intros J f m full mask [written pf pm].
  apply (next J f m full mask).
  pose proof (m _ tree) as actual. rewrite fact_rename in actual; cbn [map] in actual.
  rewrite ArithmeticTypedSourceTreeViews.tj_rename, ArithmeticArgumentPruning.unary_rename in actual.
  pose proof (m _ rank_row) as num. rewrite fact_rename in num.
  pose proof (m _ height) as ht. unfold Depth.tree in ht; rewrite DepthView.row_ren in ht.
  exact (and_intro _ _ _ (and_intro _ _ _ actual (and_intro _ _ _ num
    (and_intro _ _ _ written (and_intro _ _ _ pf pm)))) (and_intro _ _ _ ht (m _ price))).
Qed.

Theorem at_extend G t tags a c Z (world : Agreement.trace G t tags)
 (child : derives G (row (t 20) (t 21) Tree [c;Physical.declaration a]))
 (guard : derives G (RuleGraph.guard (t 20) (t 21) RuleGraph.extend a))
 (price : derives G (Le c (t 8)))
 (next : use G t tags (a 0) (a 1) (a 4) (a 5) c (a 6) Z) : derives G Z.
Proof.
  destruct (Physical.from_guards _ _ _ _ guard) as [_ [_ [_ [rank _]]]].
  exact (from_tree G t tags (a 0) (a 1) (a 4) (a 5) c (a 6) Z world child rank price next).
Qed.
Print Assumptions from_tree.
Print Assumptions at_extend.
