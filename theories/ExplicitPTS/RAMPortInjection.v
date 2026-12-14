From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import RAMPortGraph RAMPortAlgebra.
Import ListNotations.
Set Universe Polymorphism.
Section Relabel.
Context {S T:Set}(i:S->T).
Fixpoint rename {A:Set}(t:term S A):term T A:=match t with var x=>var x|node s xs=>node(i s)(map rename xs)end.
Fixpoint place {A:Set}(g:graph S A):graph T A:=match g with empty=>empty|equation x y=>equation(rename x)(rename y)
 |beside l r=>beside(place l)(place r)|fresh h=>fresh(place h)end.
Lemma rewire {A B:Set}(f:A->term S B)t:rename(sub_term f t)=sub_term(fun j=>rename(f j))(rename t).
Proof. induction t using terms;cbn;[reflexivity|f_equal;rewrite !map_map;induction H;cbn;congruence]. Qed.
Lemma raise_port {A:Set}(t:term S A):rename(raise t)=raise(rename t).
Proof. unfold raise;rewrite rewire;reflexivity. Qed.
Lemma plugging {A B:Set}(f:A->term S B)(g:graph S A):place(sub_graph f g)=sub_graph(fun j=>rename(f j))(place g).
Proof. revert B f;induction g;intros B f;cbn;f_equal;auto using rewire. rewrite IHg;apply graph_ext;intros [j|];cbn [up rename];auto using raise_port. Qed.
Lemma free_port {A:Set}(t:term S A):names(rename t)=names t.
Proof. induction t using terms;cbn;auto;induction H;cbn;congruence. Qed.
Lemma boundary {A:Set}(g:graph S A):free_names(place g)=free_names g.
Proof. induction g;cbn;rewrite ?free_port,?IHg,?IHg1,?IHg2;reflexivity. Qed.
Lemma port_root {A:Set}(t:term S A):root_names(rename t)=root_names t. Proof. destruct t;reflexivity. Qed.
Lemma visible_roots {A:Set}(g:graph S A):root_wires(place g)=root_wires g.
Proof. induction g;cbn;rewrite ?port_root,?IHg,?IHg1,?IHg2;reflexivity. Qed.
Lemma visible {A:Set}(g:graph S A):exposed(place g)<->exposed g.
Proof. induction g;cbn;rewrite ?visible_roots,?IHg,?IHg1,?IHg2;tauto. Qed.
Lemma equivalence {A:Set}(g h:graph S A):equivalent g h->equivalent(place g)(place h).
Proof. induction 1;cbn;try solve[constructor;auto|eapply across;eassumption]. rewrite plugging,raise_port;
 replace(sub_graph(fun j=>rename(lower t j))(place g))with(sub_graph(lower(rename t))(place g))by(apply graph_ext;now intros []);
 apply forward;now rewrite boundary. Qed.
Variables (ps:S->bool)(pt:T->bool)(st:S->S->option(graph@{Set Set Set Set} S nat))(tt:T->T->option(graph@{Set Set Set Set} T nat)).
Hypotheses (polar:forall s,pt(i s)=ps s)(rules:forall p n,tt(i p)(i n)=option_map place(st p n)).
Lemma port_load {A:Set}(x:term S A)xs j:rename(load x xs j)=load(rename x)(map rename xs)j.
Proof. unfold load;revert j;induction xs;intros [];cbn;auto. Qed.
Lemma host_load {A:Set}(x:term S A)xs(g:graph S nat):
 sub_graph(load(rename x)(map rename xs))(place g)=place(sub_graph(load x xs)g).
Proof. rewrite plugging;apply graph_ext;intro j;symmetry;apply port_load. Qed.
Lemma meetings {A:Set}(x y:term S A):encounter pt tt(rename x)(rename y)=option_map place(encounter ps st x y).
Proof. destruct x as [k|p xs],y as [j|n ys];try reflexivity;cbn [rename encounter];rewrite !polar;
 destruct(ps p),(ps n);try reflexivity;rewrite rules,<-map_app;destruct(st _ _);cbn [option_map];auto;f_equal;apply (host_load (node p xs) _ g). Qed.
Lemma available {A:Set}(g h:graph S A)w:scan ps st g w h->scan pt tt(place g)w(place h).
Proof. induction 1;cbn;try solve[constructor;auto];[apply skip|apply interact];rewrite meetings,H;reflexivity. Qed.
Theorem disjoint_round {A:Set}(g h:graph S A)w:round ps st g w h->round pt tt(place g)w(place h).
Proof. intros [g0 u v h0 w0 B U R E];eapply sweep;[apply equivalence,B|apply visible,U|apply available,R|apply equivalence,E]. Qed.
End Relabel.
