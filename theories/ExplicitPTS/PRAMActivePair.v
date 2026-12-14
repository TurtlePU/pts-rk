From Stdlib Require Import Arith.PeanoNat List Bool Lia Sorting.Permutation.
From PTSrk.ExplicitPTS Require Import RAMPortGraph RAMPortAlgebra RAMPortInjection.
Import ListNotations.
Set Universe Polymorphism.
Section Pairs.
Context {S:Set}(p:S->bool)(T:S->S->option(graph@{Set Set Set Set} S nat)).
Inductive pair {A:Set}:graph S A->graph S A->Prop:=
 |couple x y v:encounter p T x y=Some v->pair(equation x y)v.
Lemma single {A:Set}(g h:graph S A):pair g h->round p T g 1 h.
Proof. intros [x y t M];eapply sweep;[apply same|exact I|apply interact;exact M|apply same]. Qed.
Lemma mapped_load {A B:Set}(f:A->term S B)default xs i:
 sub_term f(load default xs i)=load(sub_term f default)(map(sub_term f)xs)i.
Proof. unfold load;revert i;induction xs;intros [];cbn;auto. Qed.
Lemma carry {A B:Set}(f:A->term S B)default xs(t:graph S nat):
 sub_graph f(sub_graph(load default xs)t)=sub_graph(load(sub_term f default)(map(sub_term f)xs))t.
Proof. rewrite graph_comp;apply graph_ext,mapped_load. Qed.
Lemma transfer {A B:Set}(f:A->term S B)(g h:graph S A):pair g h->pair(sub_graph f g)(sub_graph f h).
Proof. intros [x y t M];destruct x as [i|x xs],y as [j|y ys];try discriminate;
 cbn [sub_graph];apply couple;cbn [encounter sub_term] in M|-*;destruct(p x),(p y);try discriminate;
 destruct(T _ _)eqn:E;try discriminate;inversion M;subst;cbn [option_map];rewrite carry,map_app;reflexivity. Qed.
End Pairs.
Inductive path {S:Set}(p:S->bool)(T:S->S->option(graph@{Set Set Set Set} S nat)){A:Set}:graph S A->nat->graph S A->Prop:=
 |idle g:path p T g 0 g|step g h o n:pair p T g h->path p T h n o->path p T g(Datatypes.S n)o.
Lemma append {S:Set} p T {A:Set}(u:graph S A)n v:path p T u n v->forall w m,path p T v m w->path p T u(n+m)w.
Proof. induction 1;intros;cbn;eauto using path. Qed.
Lemma connect {S:Set} p T {A B:Set}(f:A->term S B)(g h:graph S A)n:path p T g n h->path p T(sub_graph f g)n(sub_graph f h).
Proof. induction 1;[constructor|eapply step;[apply transfer;exact H|exact IHpath]]. Qed.
Section Embed.
Context {S U:Set}(i:S->U)(p:S->bool)(q:U->bool)(T:S->S->option(graph@{Set Set Set Set} S nat))(F:U->U->option(graph@{Set Set Set Set} U nat)).
Hypotheses (polar:forall s,q(i s)=p s)(rules:forall x y,F(i x)(i y)=option_map(place i)(T x y)).
Lemma renamed {A:Set}(g h:graph S A):pair p T g h->pair q F(place i g)(place i h).
Proof. intros [x y u P];cbn [place];apply couple;now rewrite(RAMPortInjection.meetings i p q T F polar rules x y),P. Qed.
Lemma inject {A:Set}(g h:graph S A)n:path p T g n h->path q F(place i g)n(place i h).
Proof. induction 1;[constructor|eapply step;[apply renamed,H|exact IHpath]]. Qed.
End Embed.
