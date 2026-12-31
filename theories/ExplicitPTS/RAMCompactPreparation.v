From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RecordCodec FileRanks RAMDeclarations RAMFrameLanes RAMScopeFields RAMScopeLanes RAMParents RAMAncestors RAMBinding
 RAMForestDirectory RAMForestDriver RAMForestScope FileBindings RecordRequests RankComputed RankDriver HeadColumns FileRankDriver
 RequestSlots RequestSources RAMEraseArena RAMEraseDriver RAMEraseInputs
 PRAMScan PRAMProgram PRAMState PRAMRectExact MachineRun MachinePorts.
Import ListNotations.

(** All pass widths and command lists are determined by the two input sizes. *)
Definition program words bits:=
 let n:=words/4 in preprocess words Framing.library++RAMForestScope.scope n++
 RankDriver.program n (scan_depth n)++RAMEraseDriver.driver n (4+bits) (S n).

Record prepared ws bits (z:store):Prop:={
 frame_value:z 5 0=Nat.b2n (aligned ws && framed Framing.library (records ws));
 scope_value:z 58 0=Nat.b2n (RAMScopeLanes.flag (records ws));
 operands:RequestSources.ports (records ws) (RAMScopeLanes.count (records ws)) z RAMEraseInputs.sentinel;
 metadata:RAMEraseArena.meta (records ws) z;
 tables:memory_image (4+bits) (S(length (records ws))) (physical_cells (records ws)) (physical_widths (records ws)) z;
 directory:prefix_ok (records ws) z 55;
 parent_values:forall p,p<length (records ws)->z 40 p=parents (records ws) p;
 ranks:forall p,let xs:=records ws in S p<=ends xs p<=length xs->
   z 207 p=optional_word (computed xs (file_indices xs (RAMScopeLanes.count xs)) (scan_depth (length xs)) p)
}.

Lemma same_directory xs m z:prefix_ok xs m 55->
 (forall p,p<55->forall i,z p i=m p i)->prefix_ok xs z 55.
Proof.
 intros [T [E [A [G Q]]]] K;unfold prefix_ok;split;[intros i;rewrite K by lia;apply T|].
 split;[intros i;rewrite K by lia;apply E|];split;[intros i;rewrite K by lia;apply A|].
 split;[rewrite K by lia;exact G|intros t B j;rewrite K by lia;apply Q,B].
Qed.
Lemma rank_inputs_after_scope xs m:forest_view xs m->prefix_ok xs m 55->
 RankDriver.inputs xs (RAMScopeLanes.count xs) (run (RAMForestScope.scope (length xs)) m).
Proof.
 intros F Dir;destruct (scope_execute xs m F Dir) as [_ [_ [_ [_ K]]]].
 destruct (FileRankDriver.forest_inputs xs m F Dir) as [H [G [Par Gr]]];split.
 - intros c i I;rewrite K;[apply H,I|destruct c;cbn [HeadColumns.port HeadColumns.sources HeadProgram.index nth];lia
  |destruct c;discriminate].
 - split;[rewrite K by lia;exact G|split;intros p I;rewrite K by lia;auto].
Qed.
Definition time_bound n bits:=charge n+grade n+RankDriver.cost (scan_depth n)+RAMEraseDriver.cost n (4+bits).
Definition work_bound n bits:=(n+1)*(charge n+grade n)+2^scan_depth n*RankDriver.cost (scan_depth n)+
 (scan_depth (size_for n)+1)*(size_for n+1)*RAMEraseDriver.cost n (4+bits).

Theorem from_words ws bits m:(forall i,m 0 i=array ws i)->
 let n:=length (records ws) in let cs:=program (length ws) bits in
 prepared ws bits (run cs m) /\Forall legal_stage (history cs m) /\
 effort cs<=work_bound n bits /\time cs<=time_bound n bits.
Proof.
 intros Raw n cs;set (xs:=records ws);fold xs in n.
 assert (N:length ws/4=n) by (unfold n,xs,records;now rewrite length_map,length_seq).
 set (fr:=preprocess (length ws) Framing.library);set (u:=run fr m).
 set (sc:=RAMForestScope.scope n);set (s:=run sc u).
 set (rk:=RankDriver.program n (scan_depth n));set (v:=run rk s).
 set (ar:=RAMEraseDriver.driver n (4+bits) (S n));set (z:=run ar v).
 assert (Cmd:cs=fr++sc++rk++ar) by (unfold cs,program;rewrite N;reflexivity).
 assert (Out:run cs m=z) by (rewrite Cmd,!run_app;reflexivity).
 destruct (preprocessing_from_words ws m Framing.library Raw) as [Frame [F [Dir [_ [L [W T]]]]]];fold xs n fr u in Frame,F,Dir,L,W,T.
 destruct (scope_execute xs u F Dir) as [Flag [J [B [D SK]]]];fold n sc s in Flag,J,B,D,SK.
 pose proof (rank_inputs_after_scope xs u F Dir) as RI;fold n sc s in RI.
 destruct (run_ranks xs _ (scan_depth n) s (covers n) RI) as [Ranks [Q _]];fold n rk v in Ranks,Q.
 assert (RK:forall p,p<100->forall i,v p i=s p i) by (apply rank_keeps).
 destruct (after_scope_inputs xs u F Dir) as [AI [[Tag [End [Arg Count]]] Bind]];fold n sc s in AI,Tag,End,Arg,Count,Bind.
 destruct AI as [[_ H] O].
 assert (Start:RequestSlots.inputs xs (RAMScopeLanes.count xs) v).
 { repeat split;try intro i;rewrite RK by lia;auto. }
 assert (HV:forall p,p<n->v 41 p=current_h xs p) by (intros p I;rewrite RK by lia;apply H,I).
 assert (OV:forall p,p<n->v 42 p=RAMEraseRegion.owner xs p) by (intros p I;rewrite RK by lia;apply O,I).
 assert (BV:forall p,p<n->v 45 p=binder xs p (payloads xs p)) by (intros p I;rewrite RK by lia;apply Bind,I).
 destruct (append_arena xs (4+bits) (S n) v _ Start HV OV BV) as [Ports [Meta Image]];fold n ar z in Ports,Meta,Image.
 assert (Input:RAMEraseArena.inputs xs v) by (destruct Start as [VT [VE [VA _]]];split;[split;[split;[exact VT|split;assumption]|exact HV]|exact OV]).
 destruct (raw_arenas xs v (4+bits) (S n) Input) as [_ [_ [A AK]]];fold n ar z in A,AK.
 split.
 - rewrite Out;constructor;fold xs n.
   + rewrite AK,RK,SK by lia;exact Frame.
   + rewrite AK,RK by lia;exact Flag.
   + exact Ports.
   + exact Meta.
   + exact Image.
   + eapply same_directory;[exact Dir|intros p P i;rewrite AK,RK,SK by lia;reflexivity].
   + intros p I;rewrite AK,RK,SK by lia;exact (F 3 ltac:(lia) p I).
   + intros p;cbv zeta;intro I;rewrite AK by lia;exact (Ranks p I).
 - split.
   + rewrite Cmd,!history_app;fold u s v;rewrite !Forall_app;tauto.
   + destruct (static_cost n (scan_depth n) (covers n)) as [RW RT];fold rk in RW,RT.
     destruct (cost_limit n (4+bits) (S n)) as [AT AW];fold ar in AT,AW.
     destruct (append_charge fr (sc++rk++ar)) as [C1 U1];destruct (append_charge sc (rk++ar)) as [C2 U2];
     destruct (append_charge rk ar) as [C3 U3].
     rewrite Cmd,C1,U1,C2,U2,C3,U3;unfold work_bound,time_bound;split.
     * rewrite Nat.mul_add_distr_l;clear -W B RW AW;lia.
     * clear -T D RT AT;lia.
Qed.
