(** Source substitution, propositional rules and quantified logic with one
    fixed model parameter. A generalized proof never changes models. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Hw Require Syntax Theories.
From Robinson Require Import FiniteFold.
From RankFragment Require Import Reading Reference Binder Separation Choice World.
From RankFragment Require Limited Slice SliceBinder Endpoint.
Import FirstOrder FunctionalSyntax ListNotations.
Definition lift_model {n}(u:option(name n)):=option_map(map_pair(@Tuple.twice n))u.
Lemma term_syntax {n}(v w:nat->name n)s t (ok:forall i,term_at v(s i)=w i):
 term_at v(H.subst_term s t)=term_at w t.
Proof. induction t as[i|i|[|i]t ih|i a b];cbn;congruence. Qed.
Lemma lift_argument {n}(v:nat->name n)t:
 term_at(Reading.extend v)(H.ren_term S t)=map_pair Tuple.twice(term_at v t).
Proof. induction t as[i|i|[|i]t ih|i a b];cbn;try reflexivity.
 unfold map_pair in ih|-*;cbn [fst snd];rewrite ih;reflexivity. Qed.
Lemma subst ps p:forall {n}(u:option(name n))v w s,(forall i,term_at v(s i)=w i)->
 Choice.read ps u v(H.subst s p)=Choice.read ps u w p.
Proof. induction p as[a b|j a|[|j]a b|j a b c|p hp q hq|p hp|p hp];intros n u v w s ok.
 all:try (destruct u;cbn [Choice.read H.subst Limited.eval at_name];now rewrite ?(term_syntax v w s _ ok)).
 - specialize(hp _ u v w s ok);specialize(hq _ u v w s ok);destruct u;cbn [Choice.read]in *;cbn [H.subst Limited.eval at_name];now rewrite hp,hq.
 - specialize(hp _ u v w s ok);destruct u;cbn [Choice.read]in *;cbn [H.subst Limited.eval at_name];now rewrite hp.
 - pose(ih:=hp _ (lift_model u)(Reading.extend v)(Reading.extend w)(H.up_subst s)).
   assert(h:forall i,term_at(Reading.extend v)(H.up_subst s i)=Reading.extend w i).
   { intros [|i];[reflexivity|cbn [H.up_subst];rewrite lift_argument,ok;reflexivity]. }
   specialize(ih h);destruct u;cbn [Choice.read H.subst Limited.eval at_name];f_equal;f_equal;f_equal;exact ih.
Qed.
Lemma rename ps p {n} (u:option(name n))v w f (ok:forall i,v(f i)=w i):
 Choice.read ps u v(H.ren f p)=Choice.read ps u w p.
Proof. destruct u;[apply SliceBinder.rename|apply Reading.rename];exact ok. Qed.
Lemma arrow {n} ps(u:option(name n))v p q:Choice.read ps u v(H.Imp p q)=implication(Choice.read ps u v p)(Choice.read ps u v q).
Proof. destruct u;reflexivity. Qed.
Lemma negative {n} ps(u:option(name n))v p:Choice.read ps u v(H.Not p)=neg(Choice.read ps u v p).
Proof. destruct u;reflexivity. Qed.
Lemma wf_term {n} G ps(u:option(name n))v t(cl:derives G(Virtual.closed Stopped.law))(chosen:derives G(admissible ps u))
 (args:forall i,derives G(has_name ps u(v i))):derives G(has_name ps u(term_at v t)).
Proof. induction t as[i|i|[|i]t ih|i a b];try exact(Choice.standard G ps u 0 cl chosen);[apply args|].
 destruct u;cbn [term_at has_name] in *;apply conjunction_intro;
 [apply(RankExt.Law.full _ (fst(term_at v t)));exact(conjunction_left _ _ _ _ ih)|exact(conjunction_right _ _ _ _ ih)|
 apply(RankExt.Law.full _ (fst(term_at v t)));exact(conjunction_left _ _ _ _ ih)|exact(conjunction_right _ _ _ _ ih)]. Qed.
Lemma mp ps p q:law ps(H.Imp p q)->law ps p->law ps q.
Proof. intros h a n G u v cl chosen args;pose(f:=h n G u v cl chosen args);rewrite arrow in f.
 exact(implication_elim _ _ _ _ f(a _ _ _ _ cl chosen args)). Qed.
Lemma K ps p q:law ps(H.Imp p(H.Imp q p)).
Proof. intros n G u v cl chosen args;rewrite !arrow;apply implication_intro,implication_intro,under,here_rule. Qed.
Lemma S_rule ps p q r:law ps(H.Imp(H.Imp p(H.Imp q r))(H.Imp(H.Imp p q)(H.Imp p r))).
Proof. intros n G u v cl chosen args;rewrite !arrow;repeat apply implication_intro.
 eapply implication_elim;[eapply implication_elim;[apply under,under,here_rule|apply here_rule]|
 eapply implication_elim;[apply under,here_rule|apply here_rule]]. Qed.
Lemma C ps p q:law ps(H.Imp(H.Imp(H.Not p)(H.Not q))(H.Imp q p)).
Proof. intros n G u v cl chosen args;rewrite !arrow,!negative;apply implication_intro,implication_intro,classical,implication_intro.
 eapply implication_elim;[eapply implication_elim;[apply under,under,here_rule|apply here_rule]|apply under,here_rule]. Qed.
Lemma distribute ps p q:law ps(H.Imp(H.All(H.Imp p q))(H.Imp(H.All p)(H.All q))).
Proof. intros n G u v cl chosen args;rewrite !arrow;apply implication_intro,implication_intro,World.introduce;intros m J f inc x nm.
 match goal with inc:Moves.include (?a::?b::?g) _ _|-_=>
 pose(A:=Moves.proof _ _ (under (b::g) b a(here_rule g b)) _ f J inc);
 pose(B:=Moves.proof _ _ (here_rule(b::g)a) _ f J inc)end.
 rewrite read_ren in A,B;pose(fn:=World.specialize _ _ _ _ _ x nm A);rewrite arrow in fn.
 exact(implication_elim _ _ _ _ fn(World.specialize _ _ _ _ _ x nm B)). Qed.
Lemma vacuous ps p:law ps(H.Imp p(H.All(H.ren S p))).
Proof. intros n G u v cl chosen args;rewrite arrow;apply implication_intro,World.introduce;intros m J f inc x nm.
 rewrite (rename ps p _ _ (move f v) S (fun _=>eq_refl)),<-read_ren;exact(Moves.proof _ _ (here_rule _ _) _ _ _ inc). Qed.
Lemma instantiate ps p t:law ps(H.Imp(H.All p)(H.subst0 t p)).
Proof. intros n G u v cl chosen args;rewrite arrow;apply implication_intro.
 unfold H.subst0;rewrite(subst ps p u v (L.push(term_at v t)v) (H.single t) ltac:(intros [|i];reflexivity)).
 apply World.specialize;[apply under;exact(wf_term G ps u v t cl chosen args)|apply here_rule].
Qed.
Print Assumptions subst.
Print Assumptions distribute.
Print Assumptions instantiate.
