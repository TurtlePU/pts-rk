(** Bounded induction on the original six-rule certificate. Both
    application hypotheses may be specialized independently in their
    physical shortened contexts. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticFusedSymbolicVectorClock.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticTyping Require Import TypingRows TypingProgram TypingViews.
From ManuscriptProbeTelescope Require TypingInduction.
From ManuscriptPassTelescope Require LookupBanks.
From ManuscriptDeletionWalk Require Rules Services ApplicationData.
From ManuscriptPricedDeletion Require Leaves.
From ManuscriptRetainedEntry Require Entry.
From ManuscriptRetainedChain Require Reached Point.
From ManuscriptRetainedRecursive Require Step.
From ManuscriptRetainedWalk Require Driver.
From ManuscriptApplicationEntry Require View.
From ManuscriptConversionPrice Require Reserve.
From ManuscriptApplicationPrice Require Prices.
From ManuscriptApplicationEntry Require Entry.
From ManuscriptApplicationBranch Require Branch.
From ManuscriptConversionWalk Require Request Dispatch Binder.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation act f:=(mapped(rn f)).

Lemma child_moved G J p a fn f (mv:moves G J f)(ih:derives G(Request.goal p(ApplicationData.child fn a))):
 derives J(Request.goal(act f p)(ApplicationData.child fn(act f a))).
Proof.
 pose proof(mv _ ih)as rec;unfold Request.goal in rec;rewrite ArithmeticFusedSymbolicVectorClock.value_ren in rec.
 eapply(eq_rect _ (derives J)rec _);apply ArithmeticFusedSymbolicVectorClock.value_ext;[reflexivity|].
 intros i _;apply View.child_ren.
Qed.
Lemma application:Dispatch.branch elim_app.
Proof.
 intros G p a w d h r site pr extra room kids raw ih.
 assert(rec:forall fn,derives G(Request.goal p(ApplicationData.child fn a))).
 { intros [];[exact(ih 0 _ eq_refl)|exact(ih 1 _ eq_refl)]. }
 eapply (Prices.peel G a h _ (Step.original pr)); intros J f m j pred _ _.
 rewrite Step.selected_ren.
 pose (parent:=View.parent_move _ _ _ _ _ _ m site).
 eapply (Entry.from_rows J (act f p) (act f a) (act f w) _ parent
  (View.kids_move _ _ _ _ _ m kids) (View.raw_move _ _ _ _ _ m raw)).
 intros I g mv t clock wires _ sites; rewrite Step.selected_ren.
 pose (par:=View.parent_move _ _ _ _ _ _ mv parent).
 pose (pay:=Branch.price_move _ _ _ _ _ _ _ _ mv (Branch.price_move _ _ _ _ _ _ _ _ m pr)).
 pose proof (m _ extra) as first; rewrite Reserve.extra_ren in first.
 pose proof (mv _ first) as strong; rewrite Reserve.extra_ren in strong.
 pose (ordinary:=Reserve.application _ _ _ _ _ strong).
 eapply (Branch.combine _ _ _ _ _ clock _ _ _ (rn g j) par wires pay ordinary (mv _ pred)).
 intro fn; pose (here:=sites fn).
 pose (child:=child_moved _ _ _ _ fn _ mv (child_moved _ _ _ _ fn _ m (rec fn))).
 eapply (Request.invoke _ _ _ _ _ _ _ child (Reached.zero here) (Reached.fits here)
    (mv _ (m _ room)) (Reached.service here)).
 - pose (raw_here:=LookupBanks.model_at (Services.raw_banks _ _ (Reached.fixed par)) 10 ltac:(cbn;tauto)).
   exact (Prices.children_at _ _ _ _ _ _ _ _ _ raw_here wires pay ordinary (mv _ pred) fn _ _).
 - eapply Reserve.same; [reflexivity|exact strong|exact (mv _ pred)].
Qed.
Print Assumptions application.
