(** The product shell reserves 7200 tower levels beyond each selected child key. *)
From Stdlib Require Import List Lia.
From ManuscriptAnnotatedEquality Require Query Fold Clock.
From ManuscriptSignedBinders Require Church.
From ManuscriptAnnotatedHandlers Require Select Visits.
From ManuscriptAnchoredApplication Require Visit.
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
Definition room:=7200.
Definition rows V H z n A B x y ep:=And(Evidence.rows V H ep n A B x y ep)(Le(it room ep)z).
Definition template:=rows(Var 3)(Var 4)(Var 5)(Var 6)(Var 7)(Var 8)(Var 0)(Var 1)(Var 2).
Definition packet V H z n A B:=RoundLogic.locals 3 V template[V;H;z;n;A;B](fun _=>Zero).
Lemma moved V H z n A B f:rename_formula f(packet V H z n A B)=packet(rn f V)(rn f H)(rn f z)(rn f n)(rn f A)(rn f B).
Proof. apply RoundLogic.locals_ren. Qed.
Lemma layout V H z n A B a:RoundLogic.call template(RoundLogic.front 3 a++[V;H;z;n;A;B])(fun _=>Zero)=
 rows V H z n A B(a 0)(a 1)(a 2).
Proof. unfold RoundLogic.call,template,rows,Evidence.rows;cbn [subst_formula];rewrite !fact_subst,ArithmeticTermTowerBounds.iterate_subst;reflexivity. Qed.
Lemma put G V H z n A B x y ep y0 (r:derives G(Evidence.rows V H y0 n A B x y ep))(fee:le G(it room y0)z):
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
Lemma visit G e c p d D s r T n A B z (gate:Visit.frame G e c d n z)
 (leg:Visits.leg G e c d D s r T p)
 (L:Agreement.occurrence G(t e)(e 2)d D s A)(R:Agreement.occurrence G(t e)(e 2)d D r B):
 derives G(packet(e 5)(e 6)z n A B).
Proof.
 destruct gate as [world cap mark rw sw depth],leg as [strict row prior].
 eapply(Select.child _ _ _ _ _ _ _ _ _ _ _ _ _ room _ ltac:(vm_compute;lia)
   world row prior strict cap mark rw sw depth L R).
 intros J f m y _ fee req;rewrite moved.
 eapply(Evidence.read _ _ _ _ _ _ _ _ req);intros I g u x v ep data;rewrite moved.
 pose proof(u _ fee)as paid;cbn [rename_formula]in paid;rewrite ArithmeticTermTowerBounds.iterate_rename in paid.
 exact(put _ _ _ _ _ _ _ _ _ _ _ data paid).
Qed.
Lemma rows_ren V H z n A B x y ep f:rename_formula f(rows V H z n A B x y ep)=
 rows(rn f V)(rn f H)(rn f z)(rn f n)(rn f A)(rn f B)(rn f x)(rn f y)(rn f ep).
Proof. unfold rows;cbn[rename_formula];rewrite Church.rows_ren,ArithmeticTermTowerBounds.iterate_rename;reflexivity. Qed.
Print Assumptions visit.
