From Stdlib Require Import Arith.PeanoNat List Bool Lia Sorting.Permutation.
From PTSrk.ExplicitPTS Require Import RAMPortGraph.
Import ListNotations.
Set Universe Polymorphism.
Section Trees.
Context {S A:Type}.
Variable P:term S A->Prop.
Hypotheses (wire:forall x,P(var x))(agent:forall s xs,Forall P xs->P(node s xs)).
Lemma terms t:P t.
Proof. revert t;fix IH 1;intros t;destruct t as [x|s xs];[apply wire|apply agent];induction xs;constructor;auto. Qed.
End Trees.
Lemma sub_ext {S A B}(f g:A->term S B)t:(forall i,f i=g i)->sub_term f t=sub_term g t.
Proof. intro E;induction t using terms;cbn;[apply E|f_equal;induction H;cbn;congruence]. Qed.
Lemma term_comp {S A B C}(f:A->term S B)(g:B->term S C)t:sub_term g(sub_term f t)=sub_term(fun i=>sub_term g(f i))t.
Proof. induction t using terms;cbn;[reflexivity|f_equal;rewrite map_map;induction H;cbn;congruence]. Qed.
Lemma term_id {S A}(t:term S A):sub_term var t=t.
Proof. induction t using terms;cbn;[reflexivity|f_equal;induction H;cbn;congruence]. Qed.
Lemma raised {S A B}(f:A->term S B)t:sub_term(up f)(raise t)=raise(sub_term f t).
Proof. unfold raise;rewrite !term_comp;apply sub_ext;reflexivity. Qed.
Lemma lowered {S A}(t u:term S A):sub_term(lower t)(raise u)=u.
Proof. unfold raise;rewrite term_comp;change(sub_term var u=u);apply term_id. Qed.
Lemma graph_ext {S A B}(f g:A->term S B)(h:graph S A):(forall i,f i=g i)->sub_graph f h=sub_graph g h.
Proof. revert B f g;induction h;intros B f g E;cbn;f_equal;auto using sub_ext. apply IHh;intros [i|];cbn;auto;now rewrite E. Qed.
Lemma graph_comp {S A B C}(f:A->term S B)(g:B->term S C)(h:graph S A):sub_graph g(sub_graph f h)=sub_graph(fun i=>sub_term g(f i))h.
Proof. revert B C f g;induction h;intros B C f g;cbn;f_equal;auto using term_comp. rewrite IHh;apply graph_ext;intros [i|];cbn [up sub_term];auto using raised. Qed.
Lemma graph_id {S A}(h:graph S A):sub_graph var h=h.
Proof. induction h;cbn;f_equal;auto using term_id. rewrite <-IHh at 2;apply graph_ext;now intros []. Qed.
Lemma wires_sub {S A B}(f:A->term S B)t:names(sub_term f t)=flat_map(fun i=>names(f i))(names t).
Proof. induction t using terms;cbn;[now rewrite app_nil_r|];induction H;cbn;[reflexivity|now rewrite flat_map_app,H,IHForall]. Qed.
Lemma flat_single {A B}(f:A->B)xs:flat_map(fun x=>[f x])xs=map f xs.
Proof. induction xs;cbn;congruence. Qed.
Lemma wires_raised {S A}(t:term S A):names(raise t)=map (@Some A)(names t).
Proof. unfold raise;rewrite wires_sub;apply flat_single. Qed.
Lemma unbind_app {A}(l r:list(option A)):unbind(l++r)=unbind l++unbind r.
Proof. apply flat_map_app. Qed.
Lemma slots_raised {A}(xs:list A):unbind(map (@Some A)xs)=xs.
Proof. unfold unbind;induction xs;cbn;congruence. Qed.
Lemma unbind_up {S A B}(f:A->term S B)xs:unbind(flat_map(fun x=>names(up f x))xs)=flat_map(fun x=>names(f x))(unbind xs).
Proof. induction xs as [|[a|] xs IH];cbn [flat_map up names];rewrite ?unbind_app,?wires_raised,?slots_raised;cbn [unbind flat_map List.app];rewrite ?IH;reflexivity. Qed.
Lemma graph_names_sub {S A B}(f:A->term S B)(g:graph S A):free_names(sub_graph f g)=flat_map(fun i=>names(f i))(free_names g).
Proof. revert B f;induction g;intros B f;cbn;rewrite ?flat_map_app,?wires_sub,?IHg1,?IHg2,?IHg;auto using unbind_up. Qed.
Lemma none_app {A}(l r:list(option A)):occurrences(l++r)=occurrences l+occurrences r.
Proof. unfold occurrences;now rewrite filter_app,length_app. Qed.
Lemma none_raised {A}(xs:list A):occurrences(map (@Some A)xs)=0.
Proof. induction xs;cbn;auto. Qed.
Lemma none_up {S A B}(f:A->term S B)xs:occurrences(flat_map(fun x=>names(up f x))xs)=occurrences xs.
Proof. induction xs as [|[a|]xs IH];cbn [flat_map up names];rewrite ?none_app,?wires_raised,?none_raised,?IH;reflexivity. Qed.
Lemma local_sub {S A B}(f:A->term S B)(g:graph S A):bound_linear(sub_graph f g)<->bound_linear g.
Proof. revert B f;induction g;intros B f;cbn;rewrite ?IHg1,?IHg2,?IHg,?graph_names_sub,?none_up;tauto. Qed.
