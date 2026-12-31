From PTSrk.ExplicitPTS Require Import RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection RAMPortGraft.
From PTSrk.ExplicitPTS.research Require RadixBackendWire RadixScatterNextOpen.
Set Implicit Arguments.
Set Universe Polymorphism.
Definition absurd {X:Set}(e:Empty_set):X:=match e with end.
(** A closed data term can be transported past an arbitrary continuation in
    a larger alphabet using its original substitution lemma. *)
Lemma ground {S D U V:Set}(j:S->D)(h:forall X:Set,term S X)(f:U->term D V):
 (forall (X Y:Set)(k:X->term S Y),sub_term k(h X)=h Y)->sub_term f(rename j(h U))=rename j(h V).
Proof. intro Fixed;rewrite <-(Fixed Empty_set U absurd),<-(Fixed Empty_set V absurd),!rewire,term_comp;
 apply sub_ext;intros []. Qed.
Lemma active {S D U V:Set}(j:S->D)(f:U->term D V)(ps:S->bool)(pd:D->bool)
 (s:S->S->option(graph@{Set Set Set Set} S nat))(d:D->D->option(graph@{Set Set Set Set} D nat)):
 (forall z,pd(j z)=ps z)->(forall p n g,s p n=Some g->d(j p)(j n)=Some(place j g))->
 forall g l w h,RadixBackendWire.path ps s g l w h->RadixBackendWire.path pd d(graft j f g)l w(graft j f h).
Proof. intros Pol H g l w h R;induction R;[constructor|];eapply RadixBackendWire.step;[|exact IHR];destruct H0 as[x y rhs E];apply RadixBackendWire.firing;
 exact(@RadixScatterNextOpen.graft_hit _ _ j ps pd s d Pol H U V f _ _ _ E). Qed.
