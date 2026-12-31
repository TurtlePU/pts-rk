From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetVector ClosedTarget CompactScope RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection RAMPortGraft RecordRequests.
From PTSrk.ExplicitPTS.research Require Import RadixPoolEmit.
From PTSrk.ExplicitPTS.research Require RadixPoolQuery RadixPoolFlow RadixOrdinaryLift.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Lemma raw_word {U V:Set} bs(f:U->term label V):sub_term f(@word U bs)=word bs.
Proof. apply(@RadixOrdinaryLift.ground _ _ _ _ K(fun X=>@RadixPoolQuery.key X bs));intros;apply RadixPoolFlow.memory. Qed.
Lemma raw_store {U V:Set} t(f:U->term label V):sub_term f(@store U t)=store t.
Proof. apply(@RadixOrdinaryLift.ground _ _ _ _ K(fun X=>@RadixPoolSteps.mstore X t));intros;apply RadixPoolFlow.store_ground. Qed.
Definition start {U:Set} pool origin slots p q r acc(o:term label U):=equation(store pool)
 (node(K(RadixPoolHost.K(RadixPositionPorts.Mem(RadixRAMTrie.New RadixRAMTrie.Read))))[word p;node(K(RadixPoolHost.C RadixPoolHost.ReadBody))[word q;word r;store origin;store slots;c Save[acc;o]]]).
Theorem from_sites {U:Set} w lib m rs ids p q r i j code acc(o:term label U):let f:=S(S w)in let ts:=RadixJointBounds.forest lib in
 scoped_file lib=true->2*RadixArgumentLayout.lib_size lib<=2^w->RadixInternKeys.valid f m rs->
 Forall2(RadixInternKeys.has rs)(map(fun z=>RadixInternKeys.encode f(fst z))(RadixSpanBank.sites 0 ts))ids->
 nth_error(RadixPoolSites.file_at lib 0)i=Some(true,p)->nth_error(RadixPoolSites.file_at lib 0)j=Some(false,q)->In(r,code)(RadixArgumentLayout.records lib 0)->
 let pool:=RadixPoolDirectory.store_for w lib in let origin:=RadixPositionTable.origin_db w lib in let slots:=RadixPositionTable.position_db f rs ts in
 exists k d,In(r,k)(RadixJointInput.positions lib) /\let e:=RadixPositionTable.at_pos f rs(AdaptiveMarker.embed(RecordRequests.erase code),k)in
 RadixBackendWire.path pos table(start pool origin slots(digits w p)(digits w q)(digits w r)acc o)d d(out pool origin slots(digits f i)(digits f j)e acc o) /\
 (RadixPositionTable.closed0 e=true<->ClosedTarget.closed 0(RecordRequests.erase code)) /\ d<=9*w+23*f+46.
Proof. intros f ts Scope Space Good All Body Dom Real pool origin slots;set(ret:=c Save[acc;o]);
 destruct(@RadixPoolQuery.lookup unit w lib m rs ids p q r i j code(var tt)Scope Space Good All Body Dom Real)as[z[d[At[P[Closed Cp]]]]];
 set(e:=RadixPositionTable.at_pos f rs(AdaptiveMarker.embed(RecordRequests.erase code),z))in *;fold f ts pool origin slots in P;fold e in P.
 pose proof(@RadixOrdinaryLift.active _ _ _ _ K(fun _:unit=>ret)RadixPoolHost.pos pos RadixPoolHost.table table(fun _=>eq_refl)(fun p n g H=>eq_trans(native p n)(f_equal(option_map(place K))H)) _ _ _ _ P)as Run;
 unfold graft,RadixPoolQuery.request,RadixPoolQuery.response in Run;cbn [place sub_graph rename sub_term map RadixPoolQuery.mem RadixPoolHost.c]in Run;
 pose proof(@raw_word unit U)as Words;pose proof(@raw_store unit U)as Stores;unfold word in Words;unfold store in Stores;rewrite !Words,!Stores in Run.
 destruct(@emit U pool origin slots(digits f i)(digits f j)e acc o)as[h[Make Ch]];
 exists z,(d+h);split;[exact At|];cbv zeta;split;[eapply RadixBackendWire.link;[exact Run|exact Make]|split;[exact Closed|]].
 change(length(RadixPositionTable.start e))with(length(digits f z))in Ch;
 change(length(RadixPositionTable.finish e))with(length(digits f(z+ClosedTarget.size(AdaptiveMarker.embed(RecordRequests.erase code)))))in Ch;rewrite !digits_length in Ch;fold f in Cp;lia. Qed.
Print Assumptions from_sites.
