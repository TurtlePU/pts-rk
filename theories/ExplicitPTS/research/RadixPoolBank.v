From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetVector ClosedTarget CompactViews CompactScope CompactRecords ParallelJudgments RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection RAMPortGraft RecordRequests.
From PTSrk.ExplicitPTS.research Require Import RadixOperandForest RadixPoolHost RadixPoolSteps RadixPoolFlow RadixPoolQuery.
From PTSrk.ExplicitPTS.research Require RadixPoolTyped RadixPoolAssignment RadixPositionFlow RadixJointInput RadixPositionTable RadixPoolDirectory RadixInternKeys RadixJointBounds.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Definition output {U:Set} w lib mode m rs rr(h bank o:term label U):=graft K(fun x:term label U=>x)
 (RadixPositionFlow.output w lib mode m rs rr(var h)(var bank)(var(saved w lib o))).
Lemma replace_start {U:Set} (g g' h:graph label U)d v:g=g'->W.path pos table g d v h->W.path pos table g' d v h.
Proof. intros -> Path;exact Path. Qed.
Theorem joint {U:Set} w src mode pt lib(h bank o:term label U):T.represents pt(CompactRecords.library_node lib)->T.width_ok src pt->scoped_file lib=true->
 src<w->2<=w->2*RadixArgumentLayout.lib_size lib<=2^w->let ts:=RadixJointBounds.forest lib in let f:=S(S w)in exists m rs rr ids d,
 RadixInternKeys.valid f m rs /\Forall2(RadixInternKeys.has rs)(map(RadixInternKeys.encode f)ts)rr /\Forall2(RadixInternKeys.has rs)(map(fun z=>RadixInternKeys.encode f(fst z))(RadixSpanBank.sites 0 ts))ids /\
 W.path pos table(source_in w mode pt h bank o)d d(output w lib mode m rs rr h bank o) /\
 d<=8*agents pt+(47*w+src+100)*RadixArgumentLayout.lib_size lib+18*w+44+(45*f+64+4*w+17)*length(RadixJointInput.tokens lib)+2*f+21.
Proof. intros Rep Width Scoped SW Two Space ts f;destruct(@source U w mode pt lib h bank o Rep ltac:(lia))as[d[Prep C0]].
 destruct(complete Rep)as[x[-> Eq]];set(X:=(term label U:Set));set(caller:=saved w lib o);set(sub:=fun y:X=>y).
 assert(RepX:T.represents(@drawing X x)(CompactRecords.library_node lib))by(rewrite Eq;apply layout).
 pose proof(@RadixArgumentFlow.var_width U X src x Width)as Wx;
 destruct(@RadixPositionFlow.joint X w src mode(drawing x)lib(var h)(var bank)(var caller)RepX Wx Scoped SW Two Space)as[m[rs[rr[ids[t[Valid[Roots[Names[Exact[Run Ct]]]]]]]]]].
 pose proof(@W.transferred _ _ _ _ K sub RadixPositionPorts.pos pos RadixPositionPorts.table table(fun _=>eq_refl)front _ _ _ _ Run)as Go.
 assert(E0:graft K sub(place RadixPositionPorts.Old(place RadixDepthHost.Base(place RadixJointNameHost.Input(RadixJointInput.input w mode(drawing x)(var h)(var bank)(var caller)))))=
 previous w mode(drawing x)h bank caller).
 { unfold graft,RadixJointInput.input;cbn [place rename sub_graph sub_term map];rewrite !rename_twice;change(fun s=>K(RadixPositionPorts.Old(RadixDepthHost.Base(RadixJointNameHost.Input(RadixArgumentFlow.syntax s)))))with syntax;rewrite Sh.ground.
 change(sub_term sub(rename(fun s=>K(RadixPositionPorts.Old(RadixDepthHost.Base(RadixJointNameHost.Input s))))(RadixArgumentFlow.bytes(digits w 0))))with(sub_term sub(rename fromA(RadixArgumentFlow.bytes(digits w 0))));rewrite abytes,ground;reflexivity. }
 exists m,rs,rr,ids,(d+t);split;[exact Valid|];split;[exact Roots|];split;[exact Names|];split;[eapply W.link;[exact Prep|exact(replace_start E0 Go)]|].
 assert(agents(@drawing X x)=agents(@drawing U x)).
 { clear;induction x;cbn [drawing T.make agents map fold_right];rewrite !T.word_agents,?IHx,?IHx1,?IHx2,?IHx3,?IHx4;reflexivity. }
 rewrite H in Ct;fold f in Ct;nia. Qed.
Theorem typed_read {U:Set} w lib m rs ids k origin body arg decl ty(o:term label U):let f:=S(S w)in let ts:=RadixJointBounds.forest lib in
 scoped_file lib=true->2*RadixArgumentLayout.lib_size lib<=2^w->RadixInternKeys.valid f m rs->Forall2(RadixInternKeys.has rs)(map(fun z=>RadixInternKeys.encode f(fst z))(RadixSpanBank.sites 0 ts))ids->
 nth_error(requests lib)k=Some(wants_type(descriptor origin(Some(beta body arg)))(statement_field decl)ty)->
 let pool:=RadixPoolDirectory.store_for w lib in let origins:=RadixPositionTable.origin_db w lib in let positions:=RadixPositionTable.position_db f rs ts in
 exists b p a v i j t d,nth_error(RadixPoolAssignment.file lib 0)k=Some(Some((b,(p,a)),v)) /\nth_error(RadixAddressed.request_links(RadixAddressed.assign_file lib 0))k=Some(Some(i,j)) /\In(p,t)(RadixJointInput.positions lib) /\
 let entry:=RadixPositionTable.at_pos f rs(AdaptiveMarker.embed arg,t)in
 W.path pos table(request pool origins positions(digits w b)(digits w v)(digits w p)o)d d(response pool origins positions(digits f i)(digits f j)entry o) /\
 (RadixPositionTable.closed0 entry=true<->ClosedTarget.closed 0 arg) /\d<=9*w+19*f+41.
Proof. intros f ts Scoped Space Valid All Requested pool origins positions;destruct(@RadixPoolTyped.at_request lib k origin body arg decl ty Requested)as[b[p[a[v[i[j[Src[Addr[Body[Dest[Arg Eq]]]]]]]]]]].
 destruct(@lookup U w lib m rs ids b v p i j a o Scoped Space Valid All Body Dest Arg)as[t[d[Pos[Run[Closed Cost]]]]];rewrite Eq in Run,Closed;exists b,p,a,v,i,j,t,d;repeat split;try assumption;apply Closed. Qed.
Print Assumptions joint.
Print Assumptions typed_read.
