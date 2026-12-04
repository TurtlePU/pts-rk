(** Keep the common rule-14 history and receiver while selecting the two
    heights independently from the actual application decompositions. *)
From Stdlib Require Import List.
From ManuscriptSignedApplication Require Credit History.
From ManuscriptFullCutApplication Require Choices.
From ManuscriptAnnotatedEquality Require Clock Query Fold.
From ManuscriptFormedBinder Require Agreement.
From ManuscriptFormationHeight Require Depth DepthView.
From ManuscriptFormationGraph Require Children.
From ManuscriptArithmeticDecoration Require TagPackets SubjectTags Storage.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticInductionSyntax ArithmeticSourcePremiseInduction ArithmeticTypedSourceTreeViews ArithmeticTypedSourceApplicationRules ArithmeticDiscreteOrder.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation t:=Query.trace.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation rn:=rename_term.
Record gate G e c d n z:=Gate {
 world:Fold.world G e; history:derives G(Fold.history e c);
 cap:le G c(t e 8);mark:derives G(Clock.mark(t e)c z);rw:le G z(e 3);sw:le G z(e 5);
 num:derives G(fact(t e 1)(Succ(t e 0))Natural[d;n])}.
Lemma move G J f e c d n z(m:mv G J f)(g:gate G e c d n z):
 gate J(act f e)(rn f c)(rn f d)(rn f n)(rn f z).
Proof.
 destruct g as [w h cap0 pos R S dep];constructor;
 first[exact(Fold.move _ _ _ _ m w)|exact(m _ cap0)|exact(m _ R)|exact(m _ S)|
 pose proof(m _ dep)as x;rewrite fact_rename in x;exact x|
 pose proof(m _ pos)as x;rewrite Clock.mark_ren in x;exact x|
 pose proof(m _ h)as x;unfold Fold.history in x;rewrite ArithmeticInductionSyntax.before_rename,ArithmeticSourcePremiseInduction.property_rename in x;exact x].
Qed.
Definition loose e d D s p T X l:=And(fact(t e 1)(Succ(t e 0))Tree[p;tj d D s T])
 (And(SubjectTags.row(Storage.ceiling(t e 0))(e 2)p X l)(DepthView.below(t e 18)(t e 19)p(Succ(t e 8)))).
Lemma moved e d D s p T X l f:rename_formula f(loose e d D s p T X l)=
 loose(act f e)(rn f d)(rn f D)(rn f s)(rn f p)(rn f T)(rn f X)(rn f l).
Proof. unfold loose,SubjectTags.row;cbn [rename_formula];rewrite !fact_rename,DepthView.below_ren;
 cbn [map rn];rewrite ArithmeticTypedSourceTreeViews.tj_rename,TagPackets.ceiling_ren;reflexivity. Qed.
Lemma choose G e d D s p T X l Z (has:derives G(loose e d D s p T X l))
 (use:forall J f,mv G J f->Agreement.occurrence J(act f(t e))(rn f(e 2))(rn f d)(rn f D)(rn f s)(rn f X)->derives J(rename_formula f Z)):
 derives G Z.
Proof.
 eapply(Children.open_below _ _ _ _ _ _(and_right _ _ _(and_right _ _ _ has))).
 intros J f h m lt hr;apply(use J f m).
 pose proof(m _ has)as keep;rewrite moved in keep.
 exact(Agreement.Occurrence _ _ _ _ _ _ _ (rn f p)(rn f T)(rn f l)h(and_left _ _ _ keep)
 (and_left _ _ _(and_right _ _ _ keep))hr(ArithmeticDiscreteOrder.reflects _ _ _ lt)).
Qed.
Definition physical e p d D s r T:=fact(e 1)(Succ(e 0))Tree[p;ej d D s r T].
Lemma physical_ren e p d D s r T f:rename_formula f(physical e p d D s r T)=
 physical(act f e)(rn f p)(rn f d)(rn f D)(rn f s)(rn f r)(rn f T).
Proof. unfold physical;rewrite fact_rename;cbn [map];rewrite ArithmeticTypedSourceApplicationRules.ej_rename;reflexivity. Qed.
Section At.
Variables (G:list formula)(e:env)(c d n z D s r T p X Y i A l j B k:term).
Context (g:gate G e c d n z)(less:le G(Succ p)c)(tree:derives G(physical e p d D s r T)).
Theorem query (left:derives G(loose e d D s i A X l))(right:derives G(loose e d D r j B Y k)):
 derives G(Credit.packet(e 5)(e 6)z n X Y).
Proof.
 eapply(choose _ _ _ _ _ _ _ _ _ _ left);intros J f m x;rewrite Credit.moved.
 pose proof(m _ right)as other;rewrite moved in other.
 pose(g0:=move _ _ _ _ _ _ _ _ m g).
 pose proof(m _ tree)as tr;rewrite physical_ren in tr.
 eapply(choose _ _ _ _ _ _ _ _ _ _ other);intros I k0 more y;rewrite Credit.moved.
 destruct(move _ _ _ _ _ _ _ _ more g0)as [md past top atp raw six dn].
 pose proof(more _ tr)as actual;rewrite physical_ren in actual.
 eapply (Credit.at_stage I(act k0(act f e)));[exact md|exact past|exact top|exact atp|exact raw|exact six|exact(more _ (m _ less))|exact actual|exact dn|
 exact(Choices.occurrence_move _ _ _ _ _ _ _ _ _ more x)|exact y].
Qed.
End At.
Print Assumptions query.
