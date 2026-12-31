From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetVector ClosedTarget CompactScope RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection RAMPortGraft RecordRequests.
From PTSrk.ExplicitPTS.research Require Import RadixPoolHost RadixPoolSteps RadixPoolFlow.
From PTSrk.ExplicitPTS.research Require RadixPositionFlow RadixPositionScan RadixPositionTable RadixPoolDirectory RadixJointBounds RadixArgumentLayout RadixInternKeys.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Definition key {U:Set} bs:term label U:=rename K(RadixPositionScan.memword bs).
Definition mem {U:Set} s(xs:list(term label U)):=node(K(RadixPositionPorts.Mem(RadixRAMTrie.New s)))xs.
Definition request {U:Set} pool origin slots body domain arg(o:term label U):=equation(mstore pool)(mem RadixRAMTrie.Read[key body;c ReadBody[key domain;key arg;mstore origin;mstore slots;o]]).
Definition response {U:Set} pool origin slots b d e(o:term label U):=equation(c(Evidence(RadixPositionTable.closed0 e))[mstore pool;mstore origin;mstore slots;key b;key b;key d;key d;key(RadixPositionTable.start e);key(RadixPositionTable.name e);key(RadixPositionTable.finish e)])o.
Lemma ordinal {U:Set} w t k u (o:term label U):length k=w->RadixRAMTrie.fits w t->RadixRAMTrie.read k t=Some(RadixPositionTable.tag false,u,u)->exists d,
 W.path pos table(equation(mstore t)(mem RadixRAMTrie.Read[key k;o]))d d(equation(mem RadixRAMTrie.Reply[mstore t;mem(RadixRAMTrie.Value(RadixPositionTable.tag false))[key u;key u]])o) /\ d<=3*w+4*length u+8.
Proof. intros Len Fit Found;destruct(@RadixPositionScan.read unit k t(var tt)ltac:(now rewrite Len))as[d[P0 Cost]];rewrite Found in P0,Cost.
 pose proof(@W.transferred _ _ _ _ K(fun _:unit=>o)RadixPositionPorts.pos pos RadixPositionPorts.table table(fun _=>eq_refl)front _ _ _ _ P0)as Go.
 change(W.path pos table(equation(sub_term(fun _:unit=>o)(rename K(RadixPositionScan.store t)))(mem RadixRAMTrie.Read[sub_term(fun _:unit=>o)(rename K(RadixPositionScan.memword k));o]))d d
 (equation(mem RadixRAMTrie.Reply[sub_term(fun _:unit=>o)(rename K(RadixPositionScan.store t));sub_term(fun _:unit=>o)(rename K(RadixPositionScan.val_(Some(RadixPositionTable.tag false,u,u))))])o))in Go.
 rewrite !store_ground,value_ground,memory in Go;exists d;split;[exact Go|cbn[RadixRAMTrie.entry_fee]in Cost;lia]. Qed.
Lemma fitted w lib:RadixRAMTrie.fits w(RadixPoolDirectory.store_for w lib).
Proof. unfold RadixPoolDirectory.store_for;rewrite RadixPositionTable.raw_as_fill;apply RadixPositionTable.fill_keeps;[rewrite Forall_map;apply Forall_forall;intros;apply digits_length|constructor]. Qed.
Theorem lookup {U:Set} w lib m rs ids p q r i j code(o:term label U):let f:=S(S w)in let ts:=RadixJointBounds.forest lib in
 scoped_file lib=true->2*RadixArgumentLayout.lib_size lib<=2^w->RadixInternKeys.valid f m rs->
 Forall2(RadixInternKeys.has rs)(map(fun z=>RadixInternKeys.encode f(fst z))(RadixSpanBank.sites 0 ts))ids->
 nth_error(RadixPoolSites.file_at lib 0)i=Some(true,p)->nth_error(RadixPoolSites.file_at lib 0)j=Some(false,q)->In(r,code)(RadixArgumentLayout.records lib 0)->
 let pool:=RadixPoolDirectory.store_for w lib in let origin:=RadixPositionTable.origin_db w lib in let slots:=RadixPositionTable.position_db f rs ts in
 exists start d,In(r,start)(RadixJointInput.positions lib) /\ let e:=RadixPositionTable.at_pos f rs(AdaptiveMarker.embed(RecordRequests.erase code),start)in
 W.path pos table(request pool origin slots(digits w p)(digits w q)(digits w r)o)d d(response pool origin slots(digits f i)(digits f j)e o) /\
 (RadixPositionTable.closed0 e=true <->ClosedTarget.closed 0(RecordRequests.erase code)) /\ d<=9*w+19*f+41.
Proof. intros f ts Scoped Space Valid All BodyAt DomAt Arg pool origin slots.
 set(b:=digits f i);set(a:=digits f j);set(cb:=c ReadBody[key(digits w q);key(digits w r);mstore origin;mstore slots;o]);set(cd:=c ReadDomain[key b;key b;key(digits w r);mstore origin;mstore slots;o]);set(cr:=c Answer[mstore pool;key b;key b;key a;key a;o]).
 destruct(@ordinal U w pool(digits w p)b cb(digits_length _ _)(fitted w lib)(@RadixPoolDirectory.lookup lib w p true i ltac:(lia)BodyAt))as[u[Rb Cb]].
 destruct(@ordinal U w pool(digits w q)a cd(digits_length _ _)(fitted w lib)(@RadixPoolDirectory.lookup lib w q false j ltac:(lia)DomAt))as[v[Rd Cd]].
 destruct(@RadixPositionFlow.proof_read unit w m rs ids lib r code(var tt)Scoped Space Valid All Arg)as[k[z[At[P0[Closed Cost]]]]].
 set(e:=RadixPositionTable.at_pos f rs(AdaptiveMarker.embed(RecordRequests.erase code),k))in *;
 pose proof(@W.transferred _ _ _ _ K(fun _:unit=>cr)RadixPositionPorts.pos pos RadixPositionPorts.table table(fun _=>eq_refl)front _ _ _ _ P0)as G.
 change(W.path pos table(equation(sub_term(fun _:unit=>cr)(rename K(RadixPositionScan.store origin)))(mem RadixRAMTrie.Read[sub_term(fun _:unit=>cr)(rename K(RadixPositionScan.memword(digits w r)));zc RadixPositionPorts.Resolve[sub_term(fun _:unit=>cr)(rename K(RadixPositionScan.store slots));cr]]))z z
 (equation(zc(RadixPositionPorts.Found(RadixPositionTable.closed0 e))[sub_term(fun _:unit=>cr)(rename K(RadixPositionScan.store origin));sub_term(fun _:unit=>cr)(rename K(RadixPositionScan.store slots));sub_term(fun _:unit=>cr)(rename K(RadixPositionScan.memword(RadixPositionTable.start e)));sub_term(fun _:unit=>cr)(rename K(RadixPositionScan.memword(RadixPositionTable.name e)));sub_term(fun _:unit=>cr)(rename K(RadixPositionScan.memword(RadixPositionTable.finish e)))])cr))in G.
 rewrite !store_ground,!memory in G;exists k,(u+(1+(1+(v+(1+(1+(z+1)))))));split;[exact At|];cbv zeta;split.
 - eapply W.link;[exact Rb|];step1;step1;eapply W.link;[exact Rd|];step1;step1;eapply W.link;[exact G|fire].
 - split;[exact Closed|unfold b,a in *;rewrite !digits_length in Cb,Cd;fold f in Cost;lia].
Qed.
Print Assumptions lookup.
