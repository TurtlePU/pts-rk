From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Robinson Require Import FiniteFold.
From TableHierarchy Require Check Language.
From ModelQuery Require Import World Syntax.
From ModelData Require QueryColumn.
From ModelTruth Require Bridge Translate.
From HSepAdapter Require Parameters Rename Positive Trace Value Named Graph Spine.
Import ListNotations FirstOrder FunctionalSyntax.
Local Abbreviation r := Named.reg.
Local Abbreviation lhs h := (conjunction_left _ _ _ _ h).
Local Abbreviation rhs h := (conjunction_right _ _ _ _ h).
Local Abbreviation mp d a := (implication_elim _ _ _ _ d a).

Lemma predicate w s p f env (frame:Named.fields w s) :
 proves w(iff (direct(bank w)(Parameters.query p f env)(s(r(S f))::Parameters.params s p f env))
  (Named.atom s(Rename.test p f env))).
Proof.
 apply ModelTruth.Bridge.formula;[exact frame|].
 intros i hit. cbn [Translate.index]. destruct(i=?S f)eqn:eq.
 - apply Nat.eqb_eq in eq;subst;reflexivity.
 - cbn [at_slot nth]. symmetry;apply Parameters.locate,in_in_remove;[now apply Nat.eqb_neq|exact hit].
Qed.
Lemma base w s m i f env a (fresh:env i<f) (frame:Named.fields w s)(v:Graph.valid w)
 (ok:proves w(cap w 0 (s(r(env i)))))(path:Trace.path w m (s(r(env i)))a):
 proves w(iff (Graph.mem w(s(r(S f)))a)(Named.atom s(Rename.base(Spine.term m i)f env))).
Proof.
 rewrite Spine.member. set(M:=Graph.mem w(s(r(S f)))a).
 set(C:=Named.atom s(Value.column m(S(S f))(env i)(S f))).
 change(proves w(iff M C));apply conjunction_intro;apply implication_intro.
 - apply(Value.write m (push w M) s (S(S f))(env i)(S f) (s(r(env i)))a);
    try lia;try exact frame;try apply equality_refl;try apply here_rule.
   pose proof(Trace.move m w _ (wk w M) _ _ path)as d.
   change(Trace.path (push w M) m (trename(fun x=>x)(s(r(env i)))) (trename(fun x=>x)a))in d.
   rewrite !ModelChoice.Moves.term_id in d by reflexivity;exact d.
 - apply(Value.read m (push w C) s (S(S f))(env i)(S f) (s(r(env i)))a);
    try lia;try exact frame;try apply equality_refl;try apply here_rule.
   + exact(under _ _ _ v).
   + exact(under _ _ _ ok).
   + pose proof(Trace.move m w _ (wk w C) _ _ path)as d.
     change(Trace.path (push w C) m (trename(fun x=>x)(s(r(env i))))(trename(fun x=>x)a))in d.
     rewrite !ModelChoice.Moves.term_id in d by reflexivity;exact d.
Qed.
Theorem point w s m i p f env a (fresh:env i<f)(frame:Named.fields w s)(laws:Graph.valid w)
 (ok:proves w(cap w 0(s(r(env i)))))(path:Trace.path w m(s(r(env i)))a)
 (cell:proves w(QueryColumn.point(bank w)(Parameters.query p f env)(Parameters.params s p f env)
     a (s(r f))(s(r(S f))))) :
 proves w(Named.atom s(Positive.column(Spine.term m i)p f env)).
Proof.
 set(B:=Rename.base(Spine.term m i)f env);set(P:=Rename.test p f env).
 set(M:=Graph.mem w(s(r(S f)))(s(r f))).
 change(proves w(iff (Named.atom s(Check.mem(S f)f))(conjunction(Named.atom s B)(Named.atom s P)))).
 rewrite (Named.mem_at _ _ _ _ frame).
 pose proof(base w s m i f env a fresh frame laws ok path)as b.
 pose proof(predicate w s p f env frame)as pred.
 apply conjunction_intro;apply implication_intro.
 - pose proof(mp (under _ _ _ (lhs cell)) (here_rule (ctx w) M))as parts.
   apply conjunction_intro;[exact(mp(under _ _ _ (lhs b))(lhs parts))|exact(mp(under _ _ _ (lhs pred))(rhs parts))].
 - pose proof(here_rule(ctx w)(conjunction(Named.atom s B)(Named.atom s P)))as parts.
   eapply implication_elim;[exact(under _ _ _(rhs cell))|];apply conjunction_intro;
   [exact(mp(under _ _ _(rhs b))(lhs parts))|exact(mp(under _ _ _(rhs pred))(rhs parts))].
Qed.
Print Assumptions point.
