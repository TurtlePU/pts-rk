(** Keep the actual child proof key and the space between its comparison digit
    and the parent's. Both erasures remain in the common receiving six table. *)
From Stdlib Require Import List Lia.
From ManuscriptAnnotatedEquality Require Query Fold Clock.
From ManuscriptSignedApplication Require History Parts.
From ManuscriptFinalConv Require Evidence.
From ManuscriptFormedBinder Require Agreement.
From ManuscriptPassRounds Require RoundLogic.
From ManuscriptObservationCost Require Import BoundedWalk Payment.
From ManuscriptFormationHeight Require Depth DepthView.
From ManuscriptFormationGraph Require Children.
From ManuscriptArithmeticDecoration Require SubjectTags Storage TagPackets.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticTypedSourceTreeViews ArithmeticTypedSourceApplicationRules ArithmeticDiscreteOrder.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation t:=Query.trace.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation rn:=rename_term.
Definition rows V H z n A B x y ep:=And(Evidence.rows V H ep n A B x y ep)(Le(it History.mark_room ep)z).
Definition template:=rows(Var 3)(Var 4)(Var 5)(Var 6)(Var 7)(Var 8)(Var 0)(Var 1)(Var 2).
Definition packet V H z n A B:=RoundLogic.locals 3 V template[V;H;z;n;A;B](fun _=>Zero).
Lemma moved V H z n A B f:rename_formula f(packet V H z n A B)=packet(rn f V)(rn f H)(rn f z)(rn f n)(rn f A)(rn f B).
Proof. apply RoundLogic.locals_ren. Qed.
Lemma layout V H z n A B a:RoundLogic.call template(RoundLogic.front 3 a++[V;H;z;n;A;B])(fun _=>Zero)=
 rows V H z n A B(a 0)(a 1)(a 2).
Proof. unfold RoundLogic.call,template,rows,Evidence.rows;cbn [subst_formula];rewrite !fact_subst,ArithmeticTermTowerBounds.iterate_subst;reflexivity. Qed.
Lemma put G V H z n A B x y ep y0 (r:derives G(Evidence.rows V H y0 n A B x y ep))(fee:le G(it History.mark_room y0)z):
 derives G(packet V H z n A B).
Proof.
 pose(a:=fun i=>nth i[x;y;ep]Zero).
 eapply(RoundLogic.introduce G 3 V template _ _ a).
 - intros [|[|[|i]]] inside;try lia;first[exact(Payment.within _ _ _ _ _ 2(and_left _ _ _ r))|
  exact(Payment.within _ _ _ _ _ 2(and_left _ _ _(and_right _ _ _ r)))|
  exact(Payment.within _ _ _ _ _ 1(and_left _ _ _(and_right _ _ _(and_right _ _ _ r))))].
 - rewrite layout;apply and_intro;[|eapply transitive;[apply ArithmeticTermTowerBounds.monotone;exact(and_right _ _ _(and_right _ _ _(and_right _ _ _ r)))|exact fee]].
   unfold Evidence.rows;repeat first[exact(and_left _ _ _ r)|exact(and_left _ _ _(and_right _ _ _ r))|
   exact(and_left _ _ _(and_right _ _ _(and_right _ _ _ r)))|apply reflexive|apply and_intro].
Qed.
Lemma read G V H z n A B Z (src:derives G(packet V H z n A B))(use:forall J f,mv G J f->forall x y ep,
 derives J(rows(rn f V)(rn f H)(rn f z)(rn f n)(rn f A)(rn f B)x y ep)->derives J(rename_formula f Z)):derives G Z.
Proof. eapply(RoundLogic.eliminate _ 3 _ _ _ _ _ src);intros J f m v fits data;cbn[map]in data;rewrite layout in data;exact(use _ _ m _ _ _ data). Qed.
Lemma at_stage G e c p d D s r T n A B z (world:Fold.world G e)(history:derives G(Fold.history e c))
 (cap:le G c(t e 8))(mark:derives G(Clock.mark(t e)c z))(rw:le G z(e 3))(sw:le G z(e 5))(strict:le G(Succ p)c)
 (tree:derives G(fact(e 1)(Succ(e 0))Tree[p;ej d D s r T]))(depth:derives G(fact(t e 1)(Succ(t e 0))Natural[d;n]))
 (left:Agreement.occurrence G(t e)(e 2)d D s A)(right:Agreement.occurrence G(t e)(e 2)d D r B):
 derives G(packet(e 5)(e 6)z n A B).
Proof.
 eapply(History.at_child _ _ _ _ _ _ _ _ _ _ _ _ _ _ world history cap mark rw sw strict tree depth left right).
 intros J f m stage fee paid;rewrite moved.
 eapply(Evidence.read _ _ _ _ _ _ _ _ paid);intros I g mv x y key data;rewrite moved.
 pose proof(mv _ fee)as h;cbn [rename_formula]in h;rewrite ArithmeticTermTowerBounds.iterate_rename in h.
 exact(put _ _ _ _ _ _ _ _ _ _ _ data h).
Qed.
