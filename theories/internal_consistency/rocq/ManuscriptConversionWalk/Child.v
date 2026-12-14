(** The conversion rule has one recursive typing premise. Its stored key is
    field two of CConversion, and its classifier is the old source classifier. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticFusedSymbolicVectorClock.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticTyping Require Import TypingViews TypingProgram.
From ManuscriptProbeTelescope Require TypingInduction.
From ManuscriptDeletionConversion Require Assemble.
From ManuscriptRetainedChain Require Reached.
From ManuscriptRetainedRecursive Require Step.
From ManuscriptConversionPrice Require Reserve.
From ManuscriptConversionBranch Require Visit.
From ManuscriptConversionWalk Require Request.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic.
Local Abbreviation rn := rename_term.
Local Abbreviation act f := (mapped (rn f)).

Lemma moved G J p a f (m:moves G J f) (ih:derives G(Request.goal p(Assemble.child a))):
 derives J(Request.goal(act f p)(Assemble.child(act f a))).
Proof.
 pose proof(m _ ih) as row; unfold Request.goal in row; rewrite ArithmeticFusedSymbolicVectorClock.value_ren in row.
 eapply(eq_rect _ (derives J)row _); apply ArithmeticFusedSymbolicVectorClock.value_ext;[reflexivity|].
 intros [|[|[|[|[|[|[|i]]]]]]] hi;try lia;reflexivity.
Qed.

Lemma call G p a w r d j (ih:derives G(Request.goal p(Assemble.child a)))
 (room:derives G(Le(p 21)(p 25))) (site:Reached.site G p(Assemble.child a)w)
 (price:Step.prices G p(Assemble.child a)w d j) (extra:derives G(Reserve.extra w r d j)):
 derives G(Step.selected p(Assemble.child a)w d j).
Proof.
 exact(Request.invoke _ _ _ _ _ _ _ ih(Reached.zero site)(Reached.fits site)room
   (Reached.service site)price extra).
Qed.
Print Assumptions call.

Theorem at_site G p a w r d (ih:derives G(Request.goal p(Assemble.child a)))
 (room:derives G(Le(p 21)(p 25))):Visit.children G p a w r d.
Proof.
 intros J f m I g mv C clock j; cbv zeta; intros reached paid strong.
 exact (call _ _ _ _ _ _ _ (moved _ _ _ _ _ mv(moved _ _ _ _ _ m ih))
   (mv _ (m _ room)) reached paid strong).
Qed.
Print Assumptions at_site.
