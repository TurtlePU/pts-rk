From Stdlib Require Import Arith.PeanoNat Lists.List Lia.
From PTSrk.ExplicitPTS Require Import RAMPortGraph RAMPortTrace RAMPortInjection RAMPortGraft.
Set Implicit Arguments.
Set Universe Polymorphism.
Section Trace.
Context {S A:Set} (pos:S->bool) (table:S->S->option(graph@{Set Set Set Set} S nat)).
Inductive hit : graph S A -> nat -> graph S A -> Prop :=
| firing x y rhs:encounter pos table x y=Some rhs ->hit(equation x y)1 rhs.
Inductive path : graph S A->nat->nat->graph S A->Prop :=
| idle g:path g 0 0 g
| step g u v n w h:hit g v u->path u n w h->path g (1+n)(v+w)h.
Lemma one g v h:hit g v h->path g 1 v h.
Proof. intro H;replace v with (v+0) at 1 by lia;eapply step;[exact H|constructor]. Qed.
Lemma link g n w h:path g n w h->forall x d v,path h d v x->path g(n+d)(w+v)x.
Proof. induction 1;intros x d v' Run;cbn [Nat.add];[exact Run|rewrite <-Nat.add_assoc;eapply step;eauto]. Qed.
Lemma physical g d v h:path g d v h->RAMPortTrace.path pos table g d v h.
Proof. induction 1;[apply RAMPortTrace.idle|];eapply RAMPortTrace.step;[|exact IHpath];destruct H;apply RAMPortTrace.firing;assumption. Qed.
End Trace.
Theorem attach {S T A B:Set}(i:S->T)(f:A->term T B)(ps:S->bool)(pt:T->bool)
(src:S->S->option(graph@{Set Set Set Set} S nat))(dst:T->T->option(graph@{Set Set Set Set} T nat)):
 (forall s,pt(i s)=ps s)->(forall p n,dst(i p)(i n)=option_map(place i)(src p n))->
 forall g d v u,path ps src g d v u->RAMPortTrace.path pt dst(graft i f g)d v(graft i f u).
Proof.
 intros P R g d v u H;induction H;[apply RAMPortTrace.idle|]. eapply RAMPortTrace.step;[|exact IHpath].
 inversion H;subst;eapply pair_graph_step;eassumption.
Qed.
Lemma transferred {S T A B:Set}(i:S->T)(f:A->term T B)(ps:S->bool)(pt:T->bool)
(src:S->S->option(graph@{Set Set Set Set} S nat))(dst:T->T->option(graph@{Set Set Set Set} T nat)):
 (forall s,pt(i s)=ps s)->(forall p n,dst(i p)(i n)=option_map(place i)(src p n))->
 forall g d v u,path ps src g d v u->path pt dst(graft i f g)d v(graft i f u).
Proof.
 intros P R g d v u H;induction H;[constructor|]. eapply step;[|exact IHpath].
 destruct H as [ [a|p xs] [b|nn ys] rhs E ];try discriminate;apply firing.
 change (encounter pt dst (sub_term f (rename i (node p xs))) (sub_term f (rename i (node nn ys)))=
   Some(sub_graph f(place i rhs))).
 cbn [rename];rewrite match_nodes;change (option_map(sub_graph f)(encounter pt dst(rename i(node p xs))(rename i(node nn ys)))=Some(sub_graph f(place i rhs))).
 now rewrite (meetings i _ _ _ _ P R),E.
Qed.
