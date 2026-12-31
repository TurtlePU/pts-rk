From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetVector ClosedTarget CompactScope RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection RAMPortGraft RecordRequests.
From PTSrk.ExplicitPTS.research Require Import RadixPoolPad.
From PTSrk.ExplicitPTS.research Require RadixPoolEmitFlow RadixPoolEmit RadixOrdinaryLift.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Lemma raw_word {U V:Set} bs(f:U->term label V):sub_term f(@word U bs)=word bs.
Proof. apply(@RadixOrdinaryLift.ground _ _ _ _ K(fun X=>@RadixPoolEmit.word X bs));intros;apply RadixPoolEmitFlow.raw_word. Qed.
Lemma raw_store {U V:Set} t(f:U->term label V):sub_term f(@store U t)=store t.
Proof. apply(@RadixOrdinaryLift.ground _ _ _ _ K(fun X=>@RadixPoolEmit.store X t));intros;apply RadixPoolEmitFlow.raw_store. Qed.
Definition out {U:Set} p a d b x y i acc(o:term label U):=equation(k(RadixPoolEmit.C RadixPoolEmit.Complete)[store p;store a;store d;k(RadixPoolEmit.I(RadixPoolEmit.Applied b))[word x;word y;word i;acc]])o.
Theorem mixed_width {U:Set} w lib m rs ids p q r i j code acc(o:term label U):
 let k:=S(S(S w))in let f:=S(S k)in let ts:=RadixJointBounds.forest lib in
 scoped_file lib=true->2*RadixArgumentLayout.lib_size lib<=2^k->RadixInternKeys.valid f m rs->
 Forall2(RadixInternKeys.has rs)(map(fun z=>RadixInternKeys.encode f(fst z))(RadixSpanBank.sites 0 ts))ids->
 nth_error(RadixPoolSites.file_at lib 0)i=Some(true,p)->nth_error(RadixPoolSites.file_at lib 0)j=Some(false,q)->In(r,code)(RadixArgumentLayout.records lib 0)->
 p<2^w->q<2^w->r<2^w->
 let pool:=RadixPoolDirectory.store_for k lib in let origin:=RadixPositionTable.origin_db k lib in let slots:=RadixPositionTable.position_db f rs ts in
 exists z d,In(r,z)(RadixJointInput.positions lib) /\let e:=RadixPositionTable.at_pos f rs(AdaptiveMarker.embed(RecordRequests.erase code),z)in
 RadixBackendWire.path pos table(start(word(digits w p))(word(digits w q))(word(digits w r))(store pool)(store origin)(store slots)acc o)d d
 (out pool origin slots(RadixPositionTable.closed0 e)(digits f i)(digits f j)(RadixPositionTable.name e)acc o) /\
 (RadixPositionTable.closed0 e=true<->ClosedTarget.closed 0(RecordRequests.erase code)) /\ d<=6*w+9*k+23*f+52.
Proof. intros k f ts S Cp G All B D Real P Q R pool origin slots;
 destruct(@three U w p q r(store pool)(store origin)(store slots)acc o P Q R)as[l[Grow Cg]];
 destruct(@RadixPoolEmitFlow.from_sites bool k lib m rs ids p q r i j code(var true)(var false)S Cp G All B D Real)as[z[d[At[Take[Closed Cc]]]]];
 set(e:=RadixPositionTable.at_pos f rs(AdaptiveMarker.embed(RecordRequests.erase code),z))in *;fold f ts pool origin slots in Take;fold e in Take;
 set(link:=fun b:bool=>if b then acc else o);pose proof(@RadixBackendWire.transferred _ _ _ _ K link RadixPoolEmit.pos pos RadixPoolEmit.table table(fun _=>eq_refl)native _ _ _ _ Take)as Run;
 unfold graft,RadixPoolEmitFlow.start,RadixPoolEmit.out,RadixPoolEmit.emitted in Run;cbn [place sub_graph rename sub_term map RadixPoolEmit.c RadixPoolEmit.item_node]in Run;
 pose proof(@raw_word bool U)as Words;pose proof(@raw_store bool U)as Stores;unfold word in Words;unfold store in Stores;rewrite !Words,!Stores in Run;
 exists z,(l+d);split;[exact At|];cbv zeta;split;[eapply RadixBackendWire.link;[exact Grow|exact Run]|split;[exact Closed|fold f in Cc;lia]]. Qed.
Print Assumptions mixed_width.
