(** Transport the strengthened request through the physical abstraction
    body. The recursive key and weakened operand come from the old rows. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFusedSymbolicVectorClock
 ArithmeticFormulaActions ArithmeticBinaryConstructors.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticTyping Require Import TypingRows TypingProgram TypingViews.
From ManuscriptProbeTelescope Require TypingInduction.
From ManuscriptPassTelescope Require LookupBanks.
From ManuscriptDeletionWalk Require Invariant Rules Services Abstraction LambdaRule.
From ManuscriptPricedDeletion Require Leaves.
From ManuscriptRetainedEntry Require Entry View Credit.
From ManuscriptRetainedChain Require Reached Point.
From ManuscriptRetainedRecursive Require Step.
From ManuscriptConversionPrice Require Reserve.
From ManuscriptApplicationPrice Require Clocks Prices.
From ManuscriptConversionWalk Require Request Dispatch.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation act f:=(mapped(rn f)).
Lemma child_moved G J p a f (m:moves G J f)
 (ih:derives G(Request.goal p(Abstraction.body_row a))):
 derives J(Request.goal(act f p)(Abstraction.body_row(act f a))).
Proof.
 pose proof(m _ ih)as h;unfold Request.goal in h;rewrite ArithmeticFusedSymbolicVectorClock.value_ren in h.
 eapply(eq_rect _ (derives J)h _);apply ArithmeticFusedSymbolicVectorClock.value_ext;[reflexivity|].
 intros [|[|[|[|[|[|[|i]]]]]]] hi;try lia;unfold Abstraction.body_row,Abstraction.child_fields,TypingInduction.regs;
 cbn [nth rename_term];unfold TypingProgram.extend;rewrite ?ArithmeticBinaryConstructors.binary_rename;reflexivity.
Qed.
Lemma retained:Dispatch.branch intro_lam.
Proof.
 intros G p a w d h r site cost extra room children raw ih.
 pose(env:=Reached.fixed site);pose(b:=Services.raw_banks _ p env).
 pose(cp:=LookupBanks.copy _ _ b 0 10 ltac:(cbn;auto)ltac:(cbn;tauto)
  (transitive _ _ _ _ (LookupBanks.sz _ _ b)(LookupBanks.zw _ _ b))).
 pose(rank:=and_intro _ _ _ (cp _ _(raw 0 _ _ eq_refl))
   (and_intro _ _ _ (cp _ _(raw 1 _ _ eq_refl))(cp _ _(raw 2 _ _ eq_refl)))).
 assert(data:LambdaRule.packet G p a w) by exact((env,and_left _ _ _(Reached.service site),rank,children 0 _ _ eq_refl,Reached.fits site)).
 pose(rec:=ih 0 _ eq_refl).
 eapply(Step.from_packet _ _ _ _ _ _ (Reached.ambient site)(Reached.old site)data
  (and_right _ _ _(Reached.service site))cost).
 intros J f m t _. pose(rec':=child_moved _ _ p a _ m rec).
 pose proof(m _ extra)as shifted;rewrite Reserve.extra_ren in shifted.
 intros I g mv i j;cbv zeta;intros live credit pred next.
 pose proof(mv _ shifted)as inherited;rewrite Reserve.extra_ren in inherited.
 eapply(Request.invoke I (act g(act f p))(Abstraction.body_row(act g(act f a)))
   (Credit.state(act g(act f a))(act g(act f w))(act g t)i)(Succ(rn g(rn f d)))j(Succ(rn g(rn f r)))
   (child_moved _ _ _ _ _ mv rec')(Credit.zero credit)(Credit.fits credit)).
 - exact(mv _ (m _ room)).
 - exact(and_intro _ _ _(Credit.inputs credit)(Credit.guard credit)).
 - exact next.
 - exact(Reserve.lambda _ _ _ _ _ _ _ _ _ i live inherited pred).
Qed.
Print Assumptions retained.
