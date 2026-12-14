(** Reflexivity on two independent measured occurrences of the same original
    subject. The only fee is taken from the comparison digit. *)
From Stdlib Require Import List Lia.
From ManuscriptAnnotatedRefl Require State Walk Board Close.
From ManuscriptFormedBinder Require Agreement.
From ManuscriptShiftOlder Require Source.
From ManuscriptFullCutSyntax Require Donor.
From ManuscriptHeightEquality Require Resources.
From ManuscriptFinalConv Require Evidence.
From ManuscriptComparisonCases Require MeasuredPair.
From ManuscriptArithmeticDecoration Require TagInductionRules Storage SubjectTags.
From ManuscriptDeletionSeed Require SeedRows.
From ManuscriptArithmeticTyping Require TypingProgram TypingViews.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticTypedSourceTreeViews ArithmeticDomainSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation rn:=rename_term.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation raw W R:=(model W R(Succ W)).
Theorem from_tag G q r tags d C s A c x l y n W R V H z
 (src:derives G(raw q r))(tagger:derives G(SubjectTags.model(Storage.ceiling q)tags))
 (tree:derives G(fact r(Succ q)Tree[c;tj d C s A]))(level:derives G(fact r(Succ q)Natural[d;n]))
 (tag:derives G(SubjectTags.row(Storage.ceiling q)tags c x l))(same:derives G(Eq x y))
 (dst:derives G(raw W R))(six:derives G(TypingProgram.model V R(Succ W)H))
 (fee:le G(it 1280 q)z)(ow:le G z W)(ov:le G z V):derives G(Evidence.packet V H z n x y).
Proof.
 eapply(Board.allocate _ _ _ _ tagger);intros J f m S P K L M F;rewrite Evidence.moved.
 pose(e:=Board.cells(rn f q)(rn f tags)S P K L M).
 pose(ctx:=fun i=>nth i[q;r]Zero). pose(h:=MeasuredPair.original_move G J f ctx c d C s A m tree).
 pose(tag0:=MeasuredPair.tag_move G J f ctx tags c x l m tag).
 pose proof(m _ level)as lev;rewrite fact_rename in lev.
 pose proof(m _ src)as raw0;rewrite model_rename in raw0.
 pose proof(m _ tagger)as tags0;rewrite TagInductionRules.model_ren in tags0.
 pose(scope:=Donor.scope _ _ _ _ _ _ _ _ _ _ _ _ _ _ raw0 tags0(and_left _ _ _ F)(Board.scope_fee J(rn f q))h lev tag0).
 pose(chosen:=Walk.run J e (rn f c)(rn f n)(rn f x)(rn f l) F scope tag0).
 eapply(ManuscriptAnnotatedRefl.State.read _ _ _ _ _ chosen);intros I g u w code;rewrite Evidence.moved.
 pose proof(u _ F)as frame;rewrite ManuscriptAnnotatedRefl.State.moved in frame.
 pose(fund:=ManuscriptAnnotatedRefl.State.funds _ _ frame).
 pose proof(u _ (m _ dst))as dest;rewrite !model_rename in dest.
 pose proof(u _ (m _ six))as recv;rewrite !TypingViews.model_ren in recv.
 eapply(Close.write _ _ _ _ _ _ _ _ _ _ _ _ w (SeedRows.raw _ _ fund)(SeedRows.src _ _ fund)dest recv).
 - pose proof(u _ (m _ fee))as p;cbn [rename_formula]in p;rewrite !ArithmeticTermTowerBounds.iterate_rename in p.
   change (le I(it 512(rn g(it 768(rn f q))))(rn g(rn f z))).
   rewrite ArithmeticTermTowerBounds.iterate_rename,<-ArithmeticTermTowerBounds.iterate_add;exact p.
 - exact(u _ (m _ ow)).
 - exact(u _ (m _ ov)).
 - exact(u _ (m _ same)).
 - exact code.
Qed.
Theorem at_receiver G t tags d C s x y n W R V H z (world:Agreement.trace G t tags)
 (depth:derives G(fact(t 1)(Succ(t 0))Natural[d;n]))
 (left:Agreement.occurrence G t tags d C s x)(right:Agreement.occurrence G t tags d C s y)
 (dst:derives G(raw W R))(six:derives G(TypingProgram.model V R(Succ W)H))
 (fee:le G(it 1280(t 0))z)(ow:le G z W)(ov:le G z V):derives G(Evidence.packet V H z n x y).
Proof.
 pose(start:=Agreement.entry _ _ _ world).
 pose(raw0:=Resources.original _ _ (and_left _ _ _(and_right _ _ _ start))).
 pose(same:=Agreement.wires _ _ _ _ _ _ _ _ _ world depth left right).
 destruct left as [c A l h tr tag dh ph].
 exact(from_tag _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ raw0 (Agreement.tagger _ _ _ world)tr depth tag same dst six fee ow ov).
Qed.
Print Assumptions from_tag.
Print Assumptions at_receiver.
