(** Compare hereditary formulas on one selected domain and its ambient
    domain. For a universal it suffices to establish its matrix on the
    ambient observers excluded by the rank bound. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Hw Require Syntax Theories.
From Robinson Require Import FiniteFold.
From ModelChoice Require Virtual Moves.
From ClosedCut Require Stopped.
From UniformTarget Require Cut.
From UniformLogic Require Branch.
From RankFragment Require Import Reading Reference Binder Separation Choice World Calculus.
From RankFragment Require Slice.
Import FirstOrder FunctionalSyntax ListNotations.
Local Abbreviation lhs u := (conjunction_left _ _ _ _ u).
Local Abbreviation rhs u := (conjunction_right _ _ _ _ u).
Definition inputs {n} G ps(u:option(name n))(v:nat->name n):=
 derives G(Virtual.closed Stopped.law) /\ derives G(admissible ps u) /\ forall i,derives G(has_name ps u(v i)).
Lemma more {n} G ps(u:option(name n))v P:inputs G ps u v->inputs(P::G)ps u v.
Proof. intros [cl [ok args]];split;[apply under;exact cl|split;[apply under;exact ok|intro;apply under,args]]. Qed.
Lemma moving {n m} G J ps(u:option(name n)) v(f:Fin n->Fin m)(inc:Moves.include G J f):
 inputs G ps u v->inputs J ps(shift f u)(move f v).
Proof. intros [cl [ok args]];split;[exact(Stabilizer.closed_move _ _ _ _ _ inc cl)|split].
 - rewrite <-chosen_ren;exact(Moves.proof _ _ ok _ _ _ inc).
 - intro;unfold move;rewrite <-has_ren;exact(Moves.proof _ _ (args _) _ _ _ inc).
Qed.
Lemma push_inputs {n} G ps(u:option(name n))v x:inputs G ps u v->derives G(has_name ps u x)->inputs G ps u(L.push x v).
Proof. intros [cl [ok args]] h;repeat split;auto;intros [|i];[exact h|apply args]. Qed.
Lemma widen {n} G ps(u:option(name n)) x:derives G(admissible ps u)->derives G(has_name ps u x)->holds G(reference ps)x.
Proof. destruct u as[c|];intros k h;[apply(Slice.ambient _ _ _ x (rhs(lhs k)) h)|exact h]. Qed.
Definition same p:=forall n G ps(u:option(name n))v,inputs G ps u v->
 (derives G(at_name(reference ps)v p)<->derives G(read ps u v p)).
Lemma equality a b:same(H.Eq a b).
Proof. intros n G ps [c|] v ok;split;exact(fun d=>d). Qed.
Lemma member a b:same(Theories.mem a b).
Proof. intros n G ps [c|] v ok;split;exact(fun d=>d). Qed.
Lemma arrow p q:same p->same q->same(H.Imp p q).
Proof. intros P Q n G ps u v ok;rewrite Calculus.arrow;cbn [at_name];split;intro d;apply implication_intro.
 - apply(proj1(Q _ _ _ u v(more _ _ _ _ _ ok)));eapply implication_elim;[apply under;exact d|].
   apply(proj2(P _ _ _ u v(more _ _ _ _ _ ok))),here_rule.
 - apply(proj2(Q _ _ _ u v(more _ _ _ _ _ ok)));eapply implication_elim;[apply under;exact d|].
   apply(proj1(P _ _ _ u v(more _ _ _ _ _ ok))),here_rule. Qed.
Lemma denies p:same p->same(H.Not p).
Proof. intros P n G ps u v ok;rewrite negative;split;intro d;apply implication_intro;eapply implication_elim;try (apply under;exact d).
 - apply(proj2(P _ _ _ u v(more _ _ _ _ _ ok))),here_rule.
 - apply(proj1(P _ _ _ u v(more _ _ _ _ _ ok))),here_rule. Qed.
Lemma both p q:same p->same q->same(H.And p q).
Proof. intros;apply denies,arrow;[assumption|apply denies;assumption]. Qed.
Lemma iff_form p q:same p->same q->same(H.Iff p q).
Proof. intros;apply both;apply arrow;assumption. Qed.
Definition outside p:=forall n G ps(u:option(name n))v x,inputs G ps u v->holds G(reference ps)x->
 derives G(neg(has_name ps u x))->derives G(at_name(reference ps)(L.push x v)p).
Theorem all p:same p->outside p->same(H.All p).
Proof.
 intros P dead n G ps u v ok;split;intro d.
 - apply World.introduce;intros m J f inc x nm;pose(env:=moving G J _ _ _ f inc ok).
   apply(proj1(P _ _ _ _ _ (push_inputs _ _ _ _ _ env nm))).
   apply(Binder.specialize _ _ _ _ x(widen _ _ _ x(proj1(proj2 env))nm)).
   rewrite <-Binder.ren;exact(Moves.proof _ _ d _ _ _ inc).
 - apply Binder.introduce;intros m J f inc x nm;pose(u':=shift f u);pose(v':=move f v);pose(env:=moving G J _ _ _ f inc ok).
   apply(Branch.cases J(has_name ps u' x)).
   + pose(ok':=more _ _ _ _ (has_name ps u' x) env).
     apply(proj2(P _ _ _ _ _ (push_inputs _ _ _ _ _ ok'(here_rule _ _)))).
     apply(World.specialize _ _ _ _ _ x(here_rule _ _)),under;unfold u',v';rewrite <-read_ren;exact(Moves.proof _ _ d _ _ _ inc).
   + apply(dead _ _ ps u' v' x);[apply more;exact env|apply under;exact nm|apply here_rule].
Qed.
Lemma inherited {n} G ps (u:option(name n))v x a (ok:inputs G ps u v)(nm:holds G(reference ps)x)
 (edge:derives G(at_name(reference ps)(L.push x v)(Theories.mem(H.Var 0)(H.ren_term S a)))):
 derives G(has_name ps u x).
Proof. destruct ok as[cl [k args]];pose(parent:=Calculus.wf_term G ps u v a cl k args).
 cbn [Theories.mem at_name term_at]in edge;rewrite (term_ren _ v S a (fun _=>eq_refl))in edge.
 destruct u as[c|];[|exact nm]. apply conjunction_intro;[exact(lhs nm)|].
 pose(ord:=RankCut.Geometry.order_rank G _ _ (rank _ (reference ps) _ _ (lhs k))).
 exact(Cut.below_twice _ _ _ _ ord(rhs parent)(lhs(lhs edge))). Qed.
Lemma vacuous_if a p:outside(H.Imp(Theories.mem(H.Var 0)(H.ren_term S a))p).
Proof. intros n G ps u v x env nm no;apply implication_intro,source_ex_falso.
 eapply implication_elim;[apply under;exact no|apply(inherited _ ps u v x a (more _ _ _ _ _ env)(under _ _ _ nm)),here_rule]. Qed.
Lemma vacuous_neither a b:outside(H.Iff(Theories.mem(H.Var 0)(H.ren_term S a))(Theories.mem(H.Var 0)(H.ren_term S b))).
Proof. intros n G ps u v x env nm no;apply Binder.pair;apply vacuous_if with(u:=u);assumption. Qed.
Lemma vacuous_ex a p:outside(H.Not(H.And(Theories.mem(H.Var 0)(H.ren_term S a))p)).
Proof. intros n G ps u v x env nm no;apply implication_intro.
 eapply implication_elim;[apply under;exact no|apply(inherited _ ps u v x a(more _ _ _ _ _ env)(under _ _ _ nm))].
 eapply Binder.fst_hand;apply here_rule. Qed.
Theorem extensional a b:same(Theories.extensionality_formula a b).
Proof. apply iff_form;[apply equality|apply all;[apply iff_form;apply member|apply vacuous_neither]]. Qed.
Lemma subset a b:same(Theories.subset a b).
Proof. apply all;[apply arrow;apply member|apply vacuous_if]. Qed.
Theorem hierarchy a b:same(Theories.hierarchy_formula a b).
Proof. apply iff_form;[apply member|apply denies,all;[apply denies,both;[apply member|apply subset]|apply vacuous_ex]]. Qed.
Print Assumptions extensional.
Print Assumptions hierarchy.
