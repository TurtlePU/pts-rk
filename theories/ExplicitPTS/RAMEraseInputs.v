From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RecordCodec RecordRequests PRAMScan PRAMProgram PRAMState PRAMExpressions PRAMMatrix PRAMRectExact
 RAMFrameLanes RAMScopeLanes RAMScopeFields RAMForestProgram RAMForestDirectory RAMForestDriver RAMForestScope
 RAMAncestors RAMBinding RAMDeclarations RAMEraseStorage RAMEraseArena RAMEraseDriver RequestSlots RequestSources.
Definition sentinel:=load 63 (lit 0).
Lemma operand_ports xs h s:RAMEraseArena.meta xs s->RequestSlots.inputs xs h s->
 (forall p,p<length xs->s 41 p=current_h xs p)->
 (forall p,p<length xs->s 45 p=binder xs p (payloads xs p))->ports xs h s sentinel.
Proof.
 intros [_ [Pos _]] A B C;constructor;try assumption.
 - intros p I;specialize (Pos p);now rewrite (proj2 (Nat.ltb_lt p _) I) in Pos.
 - intros i p I;specialize (Pos p);rewrite (proj2 (Nat.ltb_ge p _) I) in Pos;exact Pos.
Qed.
Lemma after_scope_inputs xs m:forest_view xs m->prefix_ok xs m 55->
 let s:=run (RAMForestScope.scope (length xs)) m in
 RAMEraseArena.inputs xs s /\RequestSlots.inputs xs (RAMScopeLanes.count xs) s /\
 (forall p,p<length xs->s 45 p=binder xs p (payloads xs p)).
Proof.
 intros F Dir s;destruct (scope_execute xs m F Dir) as [_ [_ [_ [_ Keep]]]];fold s in Keep.
 destruct (to_decoded _ _ F) as [T [E A]];destruct Dir as [_ [_ [_ [Count _]]]].
 split;[unfold RAMEraseArena.inputs,RAMEraseArena.raw_inputs,decoded;repeat split;intros i;rewrite Keep by lia;
  try apply T;try apply E;try apply A;first [exact (F 10 ltac:(lia) i)|exact (F 6 ltac:(lia) i)]|].
 split;[unfold RequestSlots.inputs;repeat split;try intro i;rewrite Keep by lia;auto|].
 intros i I;rewrite Keep by lia;exact (F 11 ltac:(lia) i I).
Qed.
Theorem physical_metadata xs w top m:forest_view xs m->prefix_ok xs m 55->
 let n:=length xs in let cs:=RAMForestScope.scope n++RAMEraseDriver.driver n w top in let z:=run cs m in
 ports xs (RAMScopeLanes.count xs) z sentinel /\RAMEraseArena.meta xs z /\
 memory_image w top (physical_cells xs) (physical_widths xs) z /\z 58 0=Nat.b2n (RAMScopeLanes.flag xs) /\
 forall p,p<58->forall i,z p i=m p i.
Proof.
 intros F D n cs z;set (sc:=RAMForestScope.scope n);set (s:=run sc m);set (ar:=RAMEraseDriver.driver n w top).
 destruct (after_scope_inputs xs m F D) as [In [Dec Bind]];fold n sc s in In,Dec,Bind.
 destruct (scope_execute xs m F D) as [Flag [_ [_ [_ Keep]]]];fold n sc s in Flag,Keep.
 destruct (raw_arenas xs s w top In) as [M [Im [_ Pres]]];fold n ar in M,Im,Pres.
 assert (Out:z=run ar s) by (unfold z,cs;rewrite run_app;reflexivity).
 rewrite Out;split.
 - apply operand_ports;[exact M| | |].
   + destruct Dec as [T [E [A C]]];unfold RequestSlots.inputs;repeat split;try intro i;rewrite Pres by lia;auto.
   + intros i I;rewrite Pres by lia;exact (proj2 (proj1 In) i I).
   + intros i I;rewrite Pres by lia;apply Bind,I.
 - split;[exact M|];split;[exact Im|];split;[rewrite Pres by lia;exact Flag|intros p P i;rewrite Pres,Keep by lia;reflexivity].
Qed.
Lemma append_arena xs w top m h:RequestSlots.inputs xs h m->
 (forall p,p<length xs->m 41 p=current_h xs p)->
 (forall p,p<length xs->m 42 p=RAMEraseRegion.owner xs p)->
 (forall p,p<length xs->m 45 p=binder xs p (payloads xs p))->
 let cs:=RAMEraseDriver.driver (length xs) w top in let z:=run cs m in
 ports xs h z sentinel /\RAMEraseArena.meta xs z /\memory_image w top (physical_cells xs) (physical_widths xs) z.
Proof.
 intros D H O V cs z;destruct D as [T [E [A C]]].
 assert (Start:RAMEraseArena.inputs xs m) by (split;[split;[split;[exact T|split;assumption]|exact H]|exact O]).
 destruct (raw_arenas xs m w top Start) as [Meta [Im [_ Keep]]];fold cs z in Meta,Im,Keep.
 split;[apply operand_ports;[exact Meta| | |]|auto].
 - unfold RequestSlots.inputs;repeat split;try intro i;rewrite Keep by lia;auto.
 - intros i I;rewrite Keep by lia;apply H,I.
 - intros i I;rewrite Keep by lia;apply V,I.
Qed.
