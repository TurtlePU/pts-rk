(** The visible classifier at each typing child is part of the cut
    request.  In particular the two universe codes written on a product can
    be recovered even after the choice of fresh registers has been hidden. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticOffsetShiftProgram ArithmeticTypedSourceApplicationRules
 ArithmeticTypedSourceTreeViews ArithmeticArgumentPruning ArithmeticPairDeductions.
From ManuscriptFormationGraph Require CutCodomain.
From ManuscriptFundedStructural Require Visible.
From ManuscriptFundedVisit Require Visit.
From PTSrk.SelfConsistency Require Import ArithmeticOperationLeaves.
From ManuscriptFormationGraph Require CutFrames CutRequests CutBranches CutPlan RuleGraph Children.
From ManuscriptFundedFrame Require Frame.
From ManuscriptFormationHeight Require Depth DepthView.
From ManuscriptPassRounds Require RoundLogic.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn := rename_term.
Local Abbreviation U := (unary TSort).
Local Abbreviation raw e := (model (e 5) (e 6) (Succ (e 5))).

Lemma from_syntax G e w d C t a d' C' t' b
 (src : derives G (raw e))
 (known : derives G (CutFrames.syntax true e w (tj d C t (U a)) (tj d' C' t' (U b)))) :
 derives G (Eq a b).
Proof.
 pose (parts := Visible.typed G true e w d C t (U a) _ known).
 pose (outputs := and_right _ _ _ (and_right _ _ _ parts)).
 pose (im := and_right _ _ _ (and_right _ _ _ outputs)).
 pose (preserved := ArithmeticOperationLeaves.substitution_sort_value G (e 5) (e 6) (Succ(e 5)) (w 5) (w 4) a (w 17) src im).
 destruct (ArithmeticTypedSourceApplicationRules.tj_fields _ _ _ _ _ _ _ _ _ (and_left _ _ _ outputs))
   as [_ [_ [_ same]]].
 apply ArithmeticEquality.symmetry.
 exact (ArithmeticPairDeductions.second _ _ _ _ _ (ArithmeticEquality.transitivity _ _ _ _ same preserved)).
Qed.

Lemma from_frame G e tape d C t a d' C' t' b seed
 (src : derives G (raw e))
 (frame : derives G (CutRequests.match_frame Frame.rel true e tape (tj d C t (U a)) (tj d' C' t' (U b)) seed)) :
 derives G (Eq a b).
Proof.
 change (derives G (Or (RoundLogic.call CutCodomain.start [tape;tj d C t (U a);tj d' C' t' (U b);seed] e)
  (RoundLogic.call (Frame.opened true) [tape;tj d C t (U a);tj d' C' t' (U b);seed] e))) in frame.
 eapply or_elim;[exact frame| |].
 - rewrite Visit.anchor_at. pose(h:=here G(CutCodomain.anchor e tape(tj d C t (U a))(tj d' C' t' (U b))seed)).
   pose(left:=snd(snd(snd(ArithmeticTypedSourceApplicationRules.tj_fields _ _ _ _ _ _ _ _ _ (and_left _ _ _ h))))).
   pose(right:=snd(snd(snd(ArithmeticTypedSourceApplicationRules.tj_fields _ _ _ _ _ _ _ _ _ (and_left _ _ _(and_right _ _ _ h)))))).
   eapply ArithmeticPairDeductions.second.
   exact(ArithmeticEquality.transitivity _ _ _ _ left(ArithmeticEquality.symmetry _ _ _ right)).
 - clear frame. pose proof(here G(RoundLogic.call(Frame.opened true)[tape;tj d C t(U a);tj d' C' t'(U b);seed]e))as frame.
 rewrite Frame.opened_at in frame |-*.
 eapply (RoundLogic.eliminate _ 19 _ _ _ _ _ frame). intros J f m w fit data.
 cbn [map] in data. rewrite Frame.packet in data.
 rewrite !ArithmeticTypedSourceTreeViews.tj_rename,!ArithmeticArgumentPruning.unary_rename in data.
 pose proof (m _ (under _ _ _ src)) as md. rewrite model_rename in md.
 exact (from_syntax J (act f e) w _ _ _ _ _ _ _ _ md (and_right _ _ _ (and_left _ _ _ data))).
Qed.

Lemma from_seek G e c h p seed k d C t a d' C' t' b
 (src : derives G (raw e))
 (seek : CutRequests.seek G Frame.rel true e c (tj d C t (U a)) h (tj d' C' t' (U b)) p seed k) :
 derives G (Eq a b).
Proof.
 apply seek. intros J f tape m v fit frame.
 rewrite !ArithmeticTypedSourceTreeViews.tj_rename,!ArithmeticArgumentPruning.unary_rename in frame.
 pose proof (m _ src) as md. rewrite model_rename in md.
 exact (from_frame J (act f e) tape _ _ _ _ _ _ _ _ _ md frame).
Qed.

Theorem rank G e v c d C t a d' C' t' b
 (src : derives G (raw e))
 (below : derives G (DepthView.below (e 3) (e 4) c (v 2)))
 (port : CutBranches.port G Frame.rel true e v c (tj d C t (U a)) (tj d' C' t' (U b))) :
 derives G (Eq a b).
Proof.
 eapply (Children.open_below _ _ _ _ _ _ below). intros J f h m lt hr.
 pose (visit := port _ _ _ m lt hr).
 rewrite !ArithmeticTypedSourceTreeViews.tj_rename,!ArithmeticArgumentPruning.unary_rename in visit.
 pose proof (m _ src) as md. rewrite model_rename in md.
 exact (from_seek J (act f e) _ _ _ _ _ _ _ _ _ _ _ _ _ md visit).
Qed.
Print Assumptions rank.
