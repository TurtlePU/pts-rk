From PTSrk.ExplicitPTS Require Import RAMPortGraph RAMPortTrace RAMPortInjection.
From PTSrk.ExplicitPTS.research Require RadixBackendWire RadixScatterNextOpen.
Set Implicit Arguments.
Set Universe Polymorphism.
Lemma mapped {A B X:Set}(i:A->B)(pa:A->bool)(pb:B->bool)(ta:A->A->option(graph@{Set Set Set Set} A nat))(tb:B->B->option(graph@{Set Set Set Set} B nat)):
 (forall s,pb(i s)=pa s)->(forall p n h,ta p n=Some h->tb(i p)(i n)=Some(place i h))->forall(g:graph A X)d v h,
 RadixBackendWire.path pa ta g d v h->RadixBackendWire.path pb tb(place i g)d v(place i h).
Proof. intros Pol Rules g d v h P;induction P;[constructor|];eapply RadixBackendWire.step;[|exact IHP];destruct H;apply RadixBackendWire.firing;
 exact(@RadixScatterNextOpen.relabel_hit _ _ i pa pb ta tb Pol Rules X _ _ _ H). Qed.
Lemma extended {S X:Set}(pos:S->bool)(a b:S->S->option(graph@{Set Set Set Set} S nat)):
 (forall p n h,a p n=Some h->b p n=Some h)->forall(g:graph S X)d v h,RadixBackendWire.path pos a g d v h->RadixBackendWire.path pos b g d v h.
Proof. intros Active g d v h P;induction P.
 - apply RadixBackendWire.idle.
 - eapply RadixBackendWire.step;[|exact IHP];destruct H;apply RadixBackendWire.firing.
   destruct x as[x|p xs],y as[y|np ys];try discriminate;cbn[encounter]in H|-*;destruct(pos p),(pos np);try discriminate.
   + destruct(a p np)eqn:E;try discriminate;now rewrite(Active _ _ _ E).
   + destruct(a np p)eqn:E;try discriminate;now rewrite(Active _ _ _ E). Qed.
