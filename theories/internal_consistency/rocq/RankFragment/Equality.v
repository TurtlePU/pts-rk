(** Source equality compares both coordinates. Primitive membership is
    congruent in both arguments at every selected parameter. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Hw Require Syntax Theories.
From Robinson Require Import FiniteFold.
From HierarchyTest Require Graphs Language.
From RankSep Require Singleton.
From RankFragment Require Import Reading Binder Choice World Calculus.
Import FirstOrder FunctionalSyntax ListNotations.
Local Notation "'sh' x":=(trename fsucc x)(at level 10).
Local Notation "'zv'":=(variable fzero).
Definition same {n}(x y:name n):=hand(equal(fst x)(fst y))(equal(snd x)(snd y)).
Lemma eq_read {n} ps(u:option(name n))v a b:read ps u v(H.Eq a b)=same(term_at v a)(term_at v b).
Proof. destruct u;reflexivity. Qed.
Lemma reflexive ps a:law ps(H.Eq a a).
Proof. intros n G u v cl k args;rewrite eq_read;apply Binder.pair;eapply equality_refl. Qed.
Lemma triangle {n} G (x y z:term n):derives G(equal x y)->derives G(equal x z)->derives G(equal y z).
Proof. intros h k;pose(F:=equal (@variable(S n) fzero)(sh z)).
 assert(E:forall t,instantiate F t=equal t z)by(intro;unfold instantiate,F;cbn [fsubst tsubst fin_match];now rewrite instance_shift_term).
 rewrite <-E;eapply equality_replace;[exact h|rewrite E;exact k]. Qed.
Lemma euclid ps a b c:law ps(H.Imp(H.Eq a b)(H.Imp(H.Eq a c)(H.Eq b c))).
Proof. intros n G u v cl k args;rewrite !arrow,!eq_read;apply implication_intro,implication_intro,Binder.pair;
 eapply triangle;[eapply Binder.fst_hand;apply under,here_rule|eapply Binder.fst_hand;apply here_rule|
 eapply Binder.snd_hand;apply under,here_rule|eapply Binder.snd_hand;apply here_rule]. Qed.
Lemma fn ps j a b:law ps(H.Imp(H.Eq a b)(H.Eq(H.Fn1 j a)(H.Fn1 j b))).
Proof. intros n G u v cl k args;rewrite arrow,!eq_read;apply implication_intro,Binder.pair;
 destruct j;[eapply Binder.snd_hand;apply here_rule|apply equality_refl|eapply Binder.snd_hand;apply here_rule|apply equality_refl]. Qed.
Lemma destination {n} G(i r b j a h:term n)(eq:derives G(equal a b))(rk:derives G(equal h j))
 (edge:derives G(Graphs.member i r a h)):derives G(Graphs.member i r b j).
Proof. pose(F:=fun x y:term(S n)=>Graphs.member(sh i)(sh r)x y).
 assert(one:forall t,instantiate(F zv(sh h))t=Graphs.member i r t h)
 by(intro;unfold instantiate,F;rewrite Language.edge_sub,!instance_shift_term;reflexivity).
 assert(two:forall t,instantiate(F(sh b)zv)t=Graphs.member i r b t)
 by(intro;unfold instantiate,F;rewrite Language.edge_sub,!instance_shift_term;reflexivity).
 rewrite <-(two j);eapply equality_replace;[exact rk|rewrite two,<-(one b);eapply equality_replace;[exact eq|rewrite one;exact edge]]. Qed.
Lemma transport {n} G(a b c d:name n)(ab:derives G(same a b))(cd:derives G(same c d)):
 derives G(Separation.edge a c)->derives G(Separation.edge b d).
Proof. intro M;eapply destination;[exact(Binder.fst_hand _ _ _ cd)|exact(Binder.snd_hand _ _ _ cd)|].
 eapply Singleton.move;[exact(Binder.fst_hand _ _ _ ab)|exact(Binder.snd_hand _ _ _ ab)|exact M]. Qed.
Lemma sym {n} G(a b:name n)(ab:derives G(same a b)):derives G(same b a).
Proof. apply Binder.pair;apply eq_sym_rule;[eapply Binder.fst_hand|eapply Binder.snd_hand];exact ab. Qed.
Lemma membership ps a b c d:law ps(H.Imp(H.Eq a b)(H.Imp(H.Eq c d)(H.Iff(Theories.mem a c)(Theories.mem b d)))).
Proof. intros n G u v cl k args;rewrite !arrow,!eq_read;apply implication_intro,implication_intro.
 destruct u;apply Binder.pair;apply implication_intro;
 first [eapply transport;[apply under,under,here_rule|apply under,here_rule|apply here_rule]|
 eapply transport;[apply sym,under,under,here_rule|apply sym,under,here_rule|apply here_rule]].
Qed.
Print Assumptions membership.
