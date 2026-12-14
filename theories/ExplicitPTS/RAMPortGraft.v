From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import RAMPortGraph RAMPortAlgebra RAMPortInjection RAMPortTrace.
Import ListNotations.
Set Universe Polymorphism.
Lemma rewire_equiv {S A B:Set}(g h:graph@{Set Set Set Set} S A)(f:A->term S B):equivalent g h->equivalent(sub_graph f g)(sub_graph f h).
Proof. intro R;revert B f;induction R;intros B f;cbn [sub_graph sub_term].
 - apply same.
 - apply back,IHR.
 - eapply across;[apply IHR1|apply IHR2].
 - apply components;[apply IHR1|apply IHR2].
 - apply under_wire,IHR.
 - apply swap.
 - rewrite raised;eapply across;[apply forward;rewrite graph_names_sub,none_up;assumption|];rewrite !graph_comp;
 replace(sub_graph(fun j=>sub_term (lower(sub_term f t))(up f j))g)with(sub_graph(fun j=>sub_term f(lower t j))g)by(apply graph_ext;intros[j|];cbn [up lower sub_term];auto using eq_sym,lowered);constructor. Qed.
Lemma sub_load {S A B:Set}(f:A->term S B)x xs j:sub_term f(load x xs j)=load(sub_term f x)(map(sub_term f)xs)j.
Proof. unfold load;revert j;induction xs;intros [];cbn;auto. Qed.
Lemma pair_graph {S A B:Set}(f:A->term S B)x xs(g:graph@{Set Set Set Set} S nat):
 sub_graph(load(sub_term f x)(map(sub_term f)xs))g=sub_graph f(sub_graph(load x xs)g).
Proof. rewrite graph_comp;apply graph_ext;intro j;symmetry;apply sub_load. Qed.
Lemma match_nodes {S A B:Set}(pos:S->bool)(T:S->S->option(graph@{Set Set Set Set} S nat))(f:A->term S B)p n xs ys:
 encounter pos T(sub_term f(node p xs))(sub_term f(node n ys))=option_map(sub_graph f)(encounter pos T(node p xs)(node n ys)).
Proof. cbn [sub_term encounter];destruct(pos p),(pos n);try reflexivity;destruct(T _ _);cbn [option_map];try reflexivity;
 rewrite <-map_app;f_equal;apply(pair_graph f(node p xs)). Qed.
Definition graft {S T A B:Set}(i:S->T)(f:A->term T B)(g:graph S A):=sub_graph f(place i g).
Lemma same_graph {S T A B:Set}(i:S->T)(f:A->term T B)(g h:graph S A):equivalent g h->equivalent(graft i f g)(graft i f h).
Proof. intro E;apply rewire_equiv,equivalence,E. Qed.
Lemma pair_graph_step {S T A B:Set}(i:S->T)(f:A->term T B)(ps:S->bool)(pt:T->bool)(src:S->S->option(graph@{Set Set Set Set} S nat))(dst:T->T->option(graph@{Set Set Set Set} T nat)):
 (forall s,pt(i s)=ps s)->(forall p n,dst(i p)(i n)=option_map(place i)(src p n))->forall x y(g:graph S A),encounter ps src x y=Some g->round pt dst(graft i f(equation x y))1(graft i f g).
Proof. intros P R [a|p xs] [b|n ys] g E;try discriminate;apply firing;
 change(encounter pt dst(sub_term f(rename i(node p xs)))(sub_term f(rename i(node n ys)))=Some(sub_graph f(place i g)));
 cbn [rename];rewrite (match_nodes pt dst f (i p)(i n)(map(rename i)xs)(map(rename i)ys));change(option_map(sub_graph f)(encounter pt dst(rename i(node p xs))(rename i(node n ys)))=Some(sub_graph f(place i g)));
 rewrite (meetings i _ _ _ _ P R),E;reflexivity. Qed.
