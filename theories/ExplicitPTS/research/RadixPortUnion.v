From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection RAMPortGraft PRAMPortSignature NetNativeRules NetPortNative.
From PTSrk.ExplicitPTS.research Require RadixBackendWire RadixScatterNextOpen.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Section Overlay.
Context {A B:Set}(supply:B->option A)(identify:A->option B).
Hypotheses (decode:forall b a,supply b=Some a->identify a=Some b)
 (encode:forall a b,identify a=Some b->supply b=Some a).
Inductive label:Set:=Left(a:A)|Right(b:B).
Definition install b:=match supply b with Some a=>Left a|None=>Right b end.
Definition read k:=match k with Left a=>identify a|Right b=>match supply b with Some _=>None|None=>Some b end end.
Lemma reflect b:read(install b)=Some b.
Proof. unfold install;destruct(supply b)as[a|]eqn:E;[exact(@decode b a E)|cbn[read];now rewrite E]. Qed.
Lemma exact_label k b:read k=Some b->install b=k.
Proof. destruct k as[a|s];unfold read,install;[intro E;now rewrite(@encode a b E)|destruct(supply s)as[a|]eqn:E;try discriminate;intros H;injection H as <-;now rewrite E]. Qed.
Context(pa:A->bool)(pb:B->bool)(aa:A->nat)(ab:B->nat)
(ta:A->A->option(graph@{Set Set Set Set} A nat))(tb:B->B->option(graph@{Set Set Set Set} B nat)).
Hypotheses (pol:forall b a,supply b=Some a->pa a=pb b)(arity:forall b a,supply b=Some a->aa a=ab b).
Definition pos k:=match k with Left a=>pa a|Right b=>pb b end.
Definition aux k:=match k with Left a=>aa a|Right b=>ab b end.
Lemma installed_pol b:pos(install b)=pb b. Proof. unfold install;destruct(supply b)as[a|]eqn:E;[exact(@pol b a E)|reflexivity]. Qed.
Lemma installed_aux b:aux(install b)=ab b. Proof. unfold install;destruct(supply b)as[a|]eqn:E;[exact(@arity b a E)|reflexivity]. Qed.
Definition more p n:=match read p,read n with Some x,Some y=>option_map(place install)(tb x y)|_,_=>None end.
Definition table(p n:label):=match p,n with Left a,Left b=>option_map(place Left)(ta a b)|_,_=>more p n end.
Lemma original p n:table(Left p)(Left n)=option_map(place Left)(ta p n). Proof. reflexivity. Qed.
Lemma crossing p n g:tb p n=Some g->more(install p)(install n)=Some(place install g).
Proof. intro E;unfold more;now rewrite !reflect,E. Qed.
Hypothesis compatible:forall p n x y g,supply p=Some x->supply n=Some y->tb p n=Some g->option_map(place Left)(ta x y)=Some(place install g).
Lemma installed_hit p n g:tb p n=Some g->table(install p)(install n)=Some(place install g).
Proof. intro E;pose proof(@crossing p n g E)as H;unfold install at 1 2 in H;unfold install at 1 2;
 destruct(supply p)as[x|]eqn:P,(supply n)as[y|]eqn:N;try exact H;exact(@compatible p n x y g P N E). Qed.
Lemma supplement_bound k lim:rules_well_formed pb ab tb k->k<=lim->forall p n g,more p n=Some g->
 pos p=true /\pos n=false /\Permutation.Permutation(free_names g)(seq 0(aux p+aux n)) /\bound_linear g /\graph_arity aux g=true /\size g<=lim.
Proof. intros WF K p n g;unfold more;destruct(read p)as[x|]eqn:P,(read n)as[y|]eqn:N;try discriminate;
 destruct(tb x y)as[z|]eqn:E;try discriminate;intros H;injection H as <-;rewrite <-(@exact_label p x P),<-(@exact_label n y N);
 destruct(@embedded _ _ install pb pos ab aux tb k x y z installed_pol installed_aux WF E)as[L[R[V[D[S M]]]]];repeat split;try assumption;lia. Qed.
Theorem signature k lim:rules_well_formed pa aa ta lim->rules_well_formed pb ab tb k->k<=lim->rules_well_formed pos aux table lim.
Proof. intros WF WG K [p|p][n|n]g E;try exact(@supplement_bound k lim WG K _ _ g E).
 rewrite original in E;destruct(ta p n)as[z|]eqn:F;try discriminate;injection E as <-;exact(@embedded _ _ Left pa pos aa aux ta lim p n z(fun _=>eq_refl)(fun _=>eq_refl)WF F). Qed.
End Overlay.
Lemma grafted {A B X Y:Set}(i:A->B)(f:X->term B Y)(pa:A->bool)(pb:B->bool)(ta:A->A->option(graph@{Set Set Set Set} A nat))(tb:B->B->option(graph@{Set Set Set Set} B nat)):
 (forall s,pb(i s)=pa s)->(forall p n h,ta p n=Some h->tb(i p)(i n)=Some(place i h))->forall g d v h,
 RadixBackendWire.path pa ta g d v h->RadixBackendWire.path pb tb(graft i f g)d v(graft i f h).
Proof. intros Pol Rules g d v h P;induction P;[constructor|];eapply RadixBackendWire.step;[|exact IHP];destruct H;apply RadixBackendWire.firing;
 exact(@RadixScatterNextOpen.graft_hit _ _ i pa pb ta tb Pol Rules X Y f _ _ _ H). Qed.
Print Assumptions signature.
