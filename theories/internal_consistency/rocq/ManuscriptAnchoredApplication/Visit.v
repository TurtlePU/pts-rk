(** The local visit receives a task only for the physical equality it reads. *)
From Stdlib Require Import List Lia.
From ManuscriptAnnotatedHandlers Require Select Visits.
From ManuscriptAnnotatedEquality Require Fold Clock Query.
From ManuscriptSignedApplication Require Site Credit History.
From ManuscriptFinalConv Require Evidence.
From ManuscriptFullCutApplication Require Choices.
From ManuscriptFormedBinder Require Agreement.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation t:=Query.trace.
Local Abbreviation rn:=rename_term.
Local Abbreviation le G n m:=(derives G(Le n m)).
Record frame G e c d n z:=Frame {
 world:Fold.world G e; cap:le G c(t e 8); mark:derives G(Clock.mark(t e)c z);
 rw:le G z(e 3); sw:le G z(e 5); num:derives G(fact(t e 1)(Succ(t e 0))Natural[d;n])}.
Lemma move G J f e c d n z(m:mv G J f)(g:frame G e c d n z):
 frame J(act f e)(rn f c)(rn f d)(rn f n)(rn f z).
Proof.
 destruct g as [w top atp R S dep];constructor;
 first[exact(Fold.move _ _ _ _ m w)|exact(m _ top)|exact(m _ R)|exact(m _ S)|
 pose proof(m _ dep)as h;rewrite fact_rename in h;exact h|
 pose proof(m _ atp)as h;rewrite Clock.mark_ren in h;exact h].
Qed.
Lemma priced G e c d n z D s r T p X Y
 (g:frame G e c d n z)(leg:Visits.leg G e c d D s r T p)
 (L:Agreement.occurrence G(t e)(e 2)d D s X)(R:Agreement.occurrence G(t e)(e 2)d D r Y):
 derives G(Credit.packet(e 5)(e 6)z n X Y).
Proof.
 destruct g as [w cap0 mark0 wr vr dn],leg as [less tr ih].
 eapply(Select.child G e c p d D s r T n X Y z History.mark_room _ ltac:(vm_compute;lia)
   w tr ih less cap0 mark0 wr vr dn L R).
 intros J f m h _ fee packet;rewrite Credit.moved.
 eapply(Evidence.read _ _ _ _ _ _ _ _ packet);intros I j mv x y ep rows;rewrite Credit.moved.
 pose proof(mv _ fee)as h0;cbn [rename_formula]in h0;rewrite ArithmeticTermTowerBounds.iterate_rename in h0.
 exact(Credit.put _ _ _ _ _ _ _ _ _ _ _ rows h0).
Qed.
Theorem query G e c d n z D s r T p X Y i A l j B k (g:frame G e c d n z)(leg:Visits.leg G e c d D s r T p)
 (left:derives G(Site.loose e d D s i A X l))(right:derives G(Site.loose e d D r j B Y k)):
 derives G(Credit.packet(e 5)(e 6)z n X Y).
Proof.
 eapply(Site.choose _ _ _ _ _ _ _ _ _ _ left);intros J f m x;rewrite Credit.moved.
 pose proof(m _ right)as other;rewrite Site.moved in other.
 pose(g0:=move _ _ _ _ _ _ _ _ m g). pose(leg0:=Visits.move _ _ _ _ _ _ _ _ _ _ _ m leg).
 eapply(Site.choose _ _ _ _ _ _ _ _ _ _ other);intros I k0 more y;rewrite Credit.moved.
 exact(priced I(act k0(act f e))_ _ _ _ _ _ _ _ _ _ _ (move _ _ _ _ _ _ _ _ more g0)
 (Visits.move _ _ _ _ _ _ _ _ _ _ _ more leg0)(Choices.occurrence_move _ _ _ _ _ _ _ _ _ more x)y).
Qed.
Print Assumptions query.
