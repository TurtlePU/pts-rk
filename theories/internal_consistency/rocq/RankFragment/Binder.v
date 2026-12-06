(** Introduce and instantiate the original Hw quantifier with a named pair. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Hw Require Syntax.
From Robinson Require Import FiniteFold.
From Uniform Require Import Language.
From ModelChoice Require Moves.
From GenRule Require Rule.
From RankPrefix Require Bank.
From RankFragment Require Import Reading Reference.
Import FirstOrder FunctionalSyntax ListNotations.
Local Notation "'sh' x":=(trename fsucc x)(at level 10).
Local Notation "'zv'":=(variable fzero).
Definition move {n m}(f:Fin n->Fin m)(v:nat->name n)i:=map_pair(trename f)(v i).
Lemma ren menu p {n m}(f:Fin n->Fin m)v:
 frename f(at_name menu v p)=at_name menu(move f v)p.
Proof. rewrite <-(Rule.variable_formulas _ _ f _ (fun j=>@eq_refl _ (variable(f j))));
 apply Reading.sub;intro;unfold move,map_pair;rewrite !(Rule.variable_terms f _ (fun j=>eq_refl));reflexivity. Qed.
Lemma ext menu p {n}(v w:nat->name n)(ok:forall i,v i=w i):at_name menu v p=at_name menu w p.
Proof. rewrite <-(H.ren_id p)at 1;apply Reading.rename,ok. Qed.
Lemma same_name menu {n m}G J(f:Fin n->Fin m)(inc:Moves.include G J f)(a:name n)(nm:holds G menu a):
 holds J menu(map_pair(trename f)a).
Proof. pose(d:=Moves.proof _ _ nm _ _ J inc);unfold holds in *.
 rewrite <-(Rule.variable_formulas _ _ f _ (fun j=>@eq_refl _ (variable(f j)))),name_sub in d;
 rewrite !(Rule.variable_terms f _ (fun j=>eq_refl))in d;exact d. Qed.
Theorem specialize menu p {n} G (v:nat->name n)(a:name n)(nm:holds G menu a)
 (d:derives G(at_name menu v(H.All p))):derives G(at_name menu(L.push a v)p).
Proof. destruct a as[x h];pose(d1:=universal_elim _ _ _ x d).
 cbn [at_name] in d1;unfold instantiate in d1;cbn [fsubst]in d1.
 rewrite name_sub,(Reading.sub _ _ _ _ _ (fun _=>eq_refl)) in d1.
 pose(d2:=universal_elim _ _ _ h d1);unfold instantiate in d2;cbn [fsubst]in d2.
 rewrite name_sub,(Reading.sub _ _ _ _ _ (fun _=>eq_refl)) in d2.
 cbn [tsubst lift_sub fin_match trename]in d2;rewrite instance_shift_term in d2.
 eapply implication_elim;[|exact nm].
 erewrite <-ext;[exact d2|].
 intros [|i];unfold Reading.extend,L.push,map_pair,Tuple.twice;cbn [fst snd tsubst lift_sub fin_match trename];
 rewrite ?lift_tm,?instance_shift_term;try reflexivity;destruct(v i);reflexivity.
Qed.
Definition general {n} G menu (v:nat->name n)p:=forall m J(f:Fin n->Fin m),Moves.include G J f->
 forall y:name m,holds J menu y->derives J(at_name menu(L.push y(move f v))p).
Theorem introduce menu p {n} G v (go:@general n G menu v p):derives G(at_name menu v(H.All p)).
Proof.
 apply universal_intro,universal_intro,implication_intro.
 match goal with |-derives (?N::?J)_=>assert(inc:Moves.include G(N::J)(fun i=>fsucc(fsucc i)))end.
 { intros F H;right;apply in_map_iff;exists(frename fsucc F);split;[apply Moves.form_comp;reflexivity|now apply in_map]. }
 match goal with |-derives (?N::?J)_=>pose(d:=go _ _ _ inc (variable(fsucc fzero),zv)(here_rule J N))end.
 erewrite <-ext;[exact d|intros [|i];[reflexivity|]].
 unfold L.push,move,Reading.extend,map_pair,Tuple.twice;cbn [L.push];f_equal;symmetry;apply Moves.term_comp;reflexivity.
Qed.
Lemma choose menu p {n} G v (y:name n)(nm:holds G menu y)(body:derives G(at_name menu(L.push y v)p)):
 derives G(at_name menu v(H.Ex p)).
Proof. apply implication_intro.
 eapply implication_elim;[apply(specialize menu(H.Not p) _ v y (under _ _ _ nm)),here_rule|apply under;exact body].
Qed.
Lemma pair {n} G (A B:formula n)(a:derives G A)(b:derives G B):derives G(hand A B).
Proof. apply implication_intro;eapply implication_elim;[eapply implication_elim;[apply here_rule|apply under;exact a]|apply under;exact b]. Qed.
Lemma fst_hand {n} G (A B:formula n)(d:derives G(hand A B)):derives G A.
Proof. apply classical,implication_intro;eapply implication_elim;[apply under;exact d|].
 apply implication_intro,implication_intro;eapply implication_elim;[apply under,under,here_rule|apply under,here_rule]. Qed.
Lemma snd_hand {n} G (A B:formula n)(d:derives G(hand A B)):derives G B.
Proof. apply classical,implication_intro;eapply implication_elim;[apply under;exact d|];apply implication_intro,under,here_rule. Qed.
Print Assumptions specialize.
Print Assumptions introduce.
