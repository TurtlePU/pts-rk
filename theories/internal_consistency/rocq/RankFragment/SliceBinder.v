(** Introduce and instantiate the original Hw quantifier with a named pair. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Hw Require Syntax.
From Robinson Require Import FiniteFold.
From RankExt Require Gate.
From Uniform Require Import Language.
From ModelChoice Require Moves.
From GenRule Require Rule.
From RankPrefix Require Bank.
From RankFragment Require Import Reading Reference Binder Limited.
Import FirstOrder FunctionalSyntax ListNotations.
Local Notation "'sh' x":=(trename fsucc x)(at level 10).
Local Notation "'zv'":=(variable fzero).
Definition admitted {n} G (t:term n)(x:name n):=derives G(inside t(fst x)(snd x)).
Lemma inside_sub {n m}(f:Fin n->term m)t x h:fsubst f(inside t x h)=inside(tsubst f t)(tsubst f x)(tsubst f h).
Proof. unfold inside;cbn [fsubst];rewrite RankExt.Gate.name_sub;reflexivity. Qed.
Lemma ren {n m} (t:term n)p(f:Fin n->Fin m)v:
 frename f(Limited.eval t v p)=Limited.eval (trename f t)(move f v)p.
Proof. rewrite <-(Rule.variable_formulas _ _ f _ (fun j=>@eq_refl _ (variable(f j)))),
 <-(Rule.variable_terms f _ (fun _=>eq_refl)t);apply Limited.sub;intro;unfold move,map_pair;
 rewrite !(Rule.variable_terms f _ (fun _=>eq_refl));reflexivity. Qed.
Lemma rename p:forall {n}(t:term n)(v w:nat->name n)f,(forall i,v(f i)=w i)->
 Limited.eval t v(H.ren f p)=Limited.eval t w p.
Proof. induction p as[a b|j a|[|j]a b|j a b c|p hp q hq|p hp|p hp];intros n t v w f ok;cbn [H.ren Limited.eval at_name];
 try reflexivity;try now rewrite !(term_ren v w f _ ok).
 - now rewrite (hp _ t v w f ok),(hq _ t v w f ok).
 - now rewrite (hp _ t v w f ok).
 - f_equal;f_equal;f_equal;apply hp;intros [|i];cbn [Reading.extend L.push H.up_ren];congruence.
Qed.
Lemma ext p {n}(t:term n)(v w:nat->name n)(ok:forall i,v i=w i):Limited.eval t v p=Limited.eval t w p.
Proof. rewrite <-(H.ren_id p)at 1;apply rename,ok. Qed.
Theorem specialize {n}(t:term n)p G (v:nat->name n)(a:name n)(nm:admitted G t a)
 (d:derives G(Limited.eval t v(H.All p))):derives G(Limited.eval t(L.push a v)p).
Proof. destruct a as[x h];pose(d1:=universal_elim _ _ _ x d).
 cbn [Limited.eval] in d1;unfold instantiate in d1;cbn [fsubst]in d1.
 rewrite inside_sub,(Limited.sub _ _ _ _ _ (fun _=>eq_refl)) in d1.
 pose(d2:=universal_elim _ _ _ h d1);unfold instantiate in d2;cbn [fsubst]in d2.
 rewrite inside_sub,(Limited.sub _ _ _ _ _ (fun _=>eq_refl)) in d2.
 cbn [tsubst lift_sub fin_match trename]in d2;rewrite instance_shift_term in d2.
 eapply implication_elim;[|exact nm].
 unfold Tuple.twice in d2;rewrite lift_tm,!instance_shift_term in d2.
 erewrite <-ext;[exact d2|].
 intros [|i];unfold Reading.extend,L.push,map_pair,Tuple.twice;cbn [fst snd tsubst lift_sub fin_match trename];
 rewrite ?lift_tm,?instance_shift_term;try reflexivity;destruct(v i);reflexivity.
Qed.
Definition general {n} G t (v:nat->name n)p:=forall m J(f:Fin n->Fin m),Moves.include G J f->
 forall y:name m,admitted J (trename f t) y->derives J(Limited.eval (trename f t)(L.push y(move f v))p).
Theorem introduce {n}(t:term n)p G v (go:@general n G t v p):derives G(Limited.eval t v(H.All p)).
Proof.
 apply universal_intro,universal_intro,implication_intro.
 match goal with |-derives (?N::?J)_=>assert(inc:Moves.include G(N::J)(fun i=>fsucc(fsucc i)))end.
 { intros F H;right;apply in_map_iff;exists(frename fsucc F);split;[apply Moves.form_comp;reflexivity|now apply in_map]. }
 assert(ne:Tuple.twice t=trename(fun i=>fsucc(fsucc i))t)by(apply Moves.term_comp;reflexivity).
 match goal with |-derives (?N::?J)_=>pose(d:=go _ _ _ inc (variable(fsucc fzero),zv) ltac:(unfold admitted;cbn [fst snd];rewrite <-ne;apply here_rule))end.
 clearbody d;rewrite <-ne in d.
 erewrite <-ext;[exact d|intros [|i];[reflexivity|]].
 unfold L.push,move,Reading.extend,map_pair,Tuple.twice;cbn [L.push];f_equal;symmetry;apply Moves.term_comp;reflexivity.
Qed.
Lemma choose {n}(t:term n)p G v (y:name n)(nm:admitted G t y)(body:derives G(Limited.eval t(L.push y v)p)):
 derives G(Limited.eval t v(H.Ex p)).
Proof. apply implication_intro.
 eapply implication_elim;[apply(specialize t(H.Not p) _ v y (under _ _ _ nm)),here_rule|apply under;exact body].
Qed.
