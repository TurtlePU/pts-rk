From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import RAMPortGraph RAMPortInjection.
Set Universe Polymorphism.
Section Dynamics.
Context {S A:Set}(positive:S->bool)(T:S->S->option(graph@{Set Set Set Set} S nat)).
Inductive path:graph S A->nat->nat->graph S A->Prop:=
 |idle g:path g 0 0 g
 |step g u v n w h:round positive T g v u->path u n w h->path g (1+n)(v+w)h.
Lemma link g n w h:path g n w h->forall x d v,path h d v x->path g(n+d)(w+v)x.
Proof. induction 1;intros x d v' Run;cbn [Nat.add];[exact Run|rewrite <-Nat.add_assoc;eapply step;eauto]. Qed.
Lemma one g w h:round positive T g w h->path g 1 w h.
Proof. intro H;replace w with(w+0)at 1 by lia;eapply step;[exact H|constructor]. Qed.
Lemma reroute (left right a:graph S A) w b:equivalent left a->round positive T a w b->equivalent b right->round positive T left w right.
Proof. intros L Run R;inversion Run;subst;eapply sweep;[eapply across;eassumption|eassumption|eassumption|eapply across;eassumption]. Qed.
Lemma firing {x y:term S A}g:encounter positive T x y=Some g->round positive T(equation x y)1 g.
Proof. intro E;eapply sweep;[constructor|exact I|apply interact,E|constructor]. Qed.
End Dynamics.
