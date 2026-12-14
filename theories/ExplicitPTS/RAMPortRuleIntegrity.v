From Stdlib Require Import Arith.PeanoNat List Bool Lia Sorting.Permutation.
From PTSrk.ExplicitPTS Require Import RAMPortGraph RAMPortAlgebra RAMPortInjection.
Import ListNotations.
Set Universe Polymorphism.
Section Embedding.
Context {S T:Set}(i:S->T)(sa:S->nat)(ta:T->nat)(ports:forall s,ta(i s)=sa s).
Lemma renamed_size {A:Set}(x:term S A):agents(rename i x)=agents x.
Proof. induction x using terms;cbn;auto;rewrite map_map;induction H;cbn;congruence. Qed.
Lemma regraph_size {A:Set}(g:graph S A):size(place i g)=size g.
Proof. induction g;cbn;rewrite ?renamed_size,?IHg,?IHg1,?IHg2;reflexivity. Qed.
Lemma renamed_arity {A:Set}(x:term S A):term_arity ta(rename i x)=term_arity sa x.
Proof. induction x using terms;cbn;auto;rewrite length_map,ports;f_equal;induction H;cbn;congruence. Qed.
Lemma regraph_arity {A:Set}(g:graph S A):graph_arity ta(place i g)=graph_arity sa g.
Proof. induction g;cbn;rewrite ?renamed_arity,?IHg,?IHg1,?IHg2;reflexivity. Qed.
Lemma inside {A:Set}(g:graph S A):bound_linear(place i g)<->bound_linear g.
Proof. induction g;cbn;rewrite ?boundary,?IHg,?IHg1,?IHg2;tauto. Qed.
End Embedding.
Definition intact {S:Set}(p:S->bool)(a:S->nat)c n(g:graph@{Set Set Set Set} S nat):=p c=true /\p n=false /\Permutation(free_names g)(seq 0(a c+a n)) /\bound_linear g /\graph_arity a g=true.
Lemma inherit {S T:Set}(i:S->T)(p:S->bool)(q:T->bool)(a:S->nat)(b:T->nat)(src:S->S->option(graph@{Set Set Set Set} S nat))cap x y g:
 (forall s,q(i s)=p s)->(forall s,b(i s)=a s)->rules_well_formed p a src cap->option_map(place i)(src x y)=Some g->intact q b(i x)(i y)g.
Proof. intros P B H;destruct(src x y)as [r|]eqn:R;try discriminate;intros E;inversion E;subst;destruct(H _ _ _ R)as [X [Y [F [L [A _]]]]];unfold intact;
 rewrite !P,!B,boundary,inside,(regraph_arity _ _ _ B);tauto. Qed.
Definition limit {S:Set}(pool:list S)(T:S->S->option(graph@{Set Set Set Set} S nat)):=fold_right Nat.max 0 (flat_map(fun p=>map(fun n=>match T p n with Some g=>size g|None=>0 end)pool)pool).
Lemma in_max xs n:In n xs->n<=fold_right Nat.max 0 xs.
Proof. induction xs;[contradiction|];intros [<-|I];[apply Nat.le_max_l|eapply Nat.le_trans;[apply IHxs,I|apply Nat.le_max_r]]. Qed.
Lemma limited {S:Set}(pool:list S)T p n (g:graph@{Set Set Set Set} S nat):In p pool->In n pool->T p n=Some g->size g<=limit pool T.
Proof. intros P N R;apply in_max,in_flat_map;exists p;split;[exact P|apply in_map_iff;exists n;split;[now rewrite R|exact N]]. Qed.
