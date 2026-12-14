From Stdlib Require Import Arith.PeanoNat List Bool Lia Sorting.Permutation.
From PTSrk.ExplicitPTS Require Import RAMPortGraph RAMPortAlgebra RAMPortInjection.
Import ListNotations.
Set Universe Polymorphism.
Section Relabel.
Context {S T:Set}(i:S->T).
Lemma count_ports {A:Set}(x:term S A):agents(rename i x)=agents x.
Proof. induction x using terms;cbn [rename agents];[reflexivity|f_equal;rewrite map_map;induction H;cbn;congruence]. Qed.
Lemma allocation {A:Set}(g:graph S A):size(place i g)=size g.
Proof. induction g;cbn [place size];rewrite ?count_ports,?IHg,?IHg1,?IHg2;reflexivity. Qed.
Lemma bound_wires {A:Set}(g:graph S A):bound_linear(place i g)<->bound_linear g.
Proof. induction g;cbn [place bound_linear];rewrite ?boundary,?IHg,?IHg1,?IHg2;tauto. Qed.
Variables (source:S->nat)(dest:T->nat).
Hypothesis arities:forall s,dest(i s)=source s.
Lemma connections {A:Set}(x:term S A):term_arity dest(rename i x)=term_arity source x.
Proof. induction x using terms;cbn [rename term_arity];[reflexivity|rewrite length_map,arities;apply f_equal;induction H;cbn;congruence]. Qed.
Lemma interfaces {A:Set}(g:graph S A):graph_arity dest(place i g)=graph_arity source g.
Proof. induction g;cbn [place graph_arity];rewrite ?connections,?IHg,?IHg1,?IHg2;reflexivity. Qed.
End Relabel.
Theorem embedded {S T:Set}(i:S->T)(sp:S->bool)(tp:T->bool)sa ta st B p n g:
 (forall s,tp(i s)=sp s)->(forall s,ta(i s)=sa s)->rules_well_formed sp sa st B->st p n=Some g->
 tp(i p)=true /\tp(i n)=false /\Permutation(free_names(place i g))(seq 0(ta(i p)+ta(i n))) /\
 bound_linear(place i g) /\graph_arity ta(place i g)=true /\size(place i g)<=B.
Proof. intros P A Rules Row;destruct(Rules _ _ _ Row)as [U [N [W [D [Ar C]]]]];rewrite !P,!A,boundary,bound_wires,(interfaces i sa ta A),allocation;auto. Qed.
