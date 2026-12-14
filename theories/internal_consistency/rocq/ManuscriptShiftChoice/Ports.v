(** The visible classifier at each typing child is part of the weakening
    request.  In particular the two universe codes written on a product can
    be recovered even after the choice of fresh registers has been hidden. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticOffsetShiftProgram ArithmeticTypedSourceApplicationRules
 ArithmeticTypedSourceTreeViews ArithmeticArgumentPruning ArithmeticPairDeductions.
From ManuscriptCutOffset Require Actions Hidden.
From ManuscriptFundedStructural Require Visible Stage.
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
 (src : derives G (raw e)) (off : derives G (Actions.physical e))
 (known : derives G (CutFrames.syntax false e w (tj d C t (U a)) (tj d' C' t' (U b)))) :
 derives G (Eq a b).
Proof.
 pose (parts := Visible.typed G false e w d C t (U a) _ known).
 pose (outputs := and_right _ _ _ (and_right _ _ _ parts)).
 pose (im := and_right _ _ _ (and_right _ _ _ outputs)).
 pose (preserved := Stage.sort_value G false e (w 5) (w 4) a (w 17) src off im).
 destruct (ArithmeticTypedSourceApplicationRules.tj_fields _ _ _ _ _ _ _ _ _ (and_left _ _ _ outputs))
   as [_ [_ [_ same]]].
 apply ArithmeticEquality.symmetry.
 exact (ArithmeticPairDeductions.second _ _ _ _ _ (ArithmeticEquality.transitivity _ _ _ _ same preserved)).
Qed.

Lemma from_frame G e tape d C t a d' C' t' b seed
 (src : derives G (raw e)) (off : derives G (Actions.physical e))
 (frame : derives G (CutRequests.match_frame Frame.rel false e tape (tj d C t (U a)) (tj d' C' t' (U b)) seed)) :
 derives G (Eq a b).
Proof.
 change (derives G (RoundLogic.call (Frame.opened false) [tape;tj d C t (U a);tj d' C' t' (U b);seed] e)) in frame.
 rewrite Frame.opened_at in frame.
 eapply (RoundLogic.eliminate _ 19 _ _ _ _ _ frame). intros J f m w fit data.
 cbn [map] in data. rewrite Frame.packet in data.
 rewrite !ArithmeticTypedSourceTreeViews.tj_rename,!ArithmeticArgumentPruning.unary_rename in data.
 pose proof (m _ src) as md. rewrite model_rename in md.
 pose proof (m _ off) as table. rewrite Hidden.physical_ren in table.
 exact (from_syntax J (act f e) w _ _ _ _ _ _ _ _ md table (and_right _ _ _ (and_left _ _ _ data))).
Qed.

Lemma from_seek G e c h p seed k d C t a d' C' t' b
 (src : derives G (raw e)) (off : derives G (Actions.physical e))
 (seek : CutRequests.seek G Frame.rel false e c (tj d C t (U a)) h (tj d' C' t' (U b)) p seed k) :
 derives G (Eq a b).
Proof.
 apply seek. intros J f tape m v fit frame.
 rewrite !ArithmeticTypedSourceTreeViews.tj_rename,!ArithmeticArgumentPruning.unary_rename in frame.
 pose proof (m _ src) as md. rewrite model_rename in md.
 pose proof (m _ off) as table. rewrite Hidden.physical_ren in table.
 exact (from_frame J (act f e) tape _ _ _ _ _ _ _ _ _ md table frame).
Qed.

Theorem rank G e v c d C t a d' C' t' b
 (src : derives G (raw e)) (off : derives G (Actions.physical e))
 (below : derives G (DepthView.below (e 3) (e 4) c (v 2)))
 (port : CutBranches.port G Frame.rel false e v c (tj d C t (U a)) (tj d' C' t' (U b))) :
 derives G (Eq a b).
Proof.
 eapply (Children.open_below _ _ _ _ _ _ below). intros J f h m lt hr.
 pose (visit := port _ _ _ m lt hr).
 rewrite !ArithmeticTypedSourceTreeViews.tj_rename,!ArithmeticArgumentPruning.unary_rename in visit.
 pose proof (m _ src) as md. rewrite model_rename in md.
 pose proof (m _ off) as table. rewrite Hidden.physical_ren in table.
 exact (from_seek J (act f e) _ _ _ _ _ _ _ _ _ _ _ _ _ md table visit).
Qed.
Print Assumptions rank.
