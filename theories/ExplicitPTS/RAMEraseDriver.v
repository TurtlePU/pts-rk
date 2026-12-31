From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RAMFrameLanes RecordCodec PRAMScan PRAMProgram PRAMState MachineRun MachinePorts
 RankCost RAMErasePacking RAMEraseScan RAMErasePointers RAMEraseGather RAMEraseColumns RAMEraseProgram RAMEraseBudget RAMEraseArena
 PRAMInputBounds RAMEraseTables BankLayout PRAMNames PRAMTables PRAMClassifier PRAMClosed PRAMRectExact.
Import ListNotations.
Definition sample n:=repeat (Cell None 0) n.
Definition size_for n:=S n+S(2*2^scan_depth n).
Lemma stride_size xs:stride xs=size_for (length xs). Proof. reflexivity. Qed.
Lemma build_length xs ys:length xs=length ys->build xs=build ys.
Proof.
 intro L;unfold build;apply flat_map_ext;intro k;unfold recipe,RAMEraseProgram.padding,width_cmd,boundary_command,
 safe_cmd,acc_cmd,diff_cmd,extent_cmd,gather_slot,addr_cmd,record_cmd,reorder,select_cmd,lanes_out,capacity,rounds;now rewrite L.
Qed.
Lemma program_length xs ys:length xs=length ys->program xs=program ys.
Proof.
 intro L;unfold program,erasure;rewrite (build_length _ _ L);unfold RAMEraseArena.columns,collect,finish,stride,lanes_out,capacity,rounds;now rewrite L.
Qed.
Definition driver n w top:=program (sample n)++tables (size_for n) w top.
Lemma columns_charge xs:time (RAMEraseArena.columns xs)<=220 /\effort (RAMEraseArena.columns xs)<=stride xs*220.
Proof.
 set (cs:=RAMEraseArena.columns xs);assert (T:time cs<=220).
 { cbn [cs RAMEraseArena.columns fields finish raw_cmd collect List.map List.app time raw_value word_raw concatenate read_word
   lane_program budget expression_bound plusE minusE ltE eqE Nat.max Nat.add];lia. }
 split;[exact T|eapply Nat.le_trans;[apply bounded_width|apply Nat.mul_le_mono_l,T]].
 unfold cs,RAMEraseArena.columns,fields,finish;cbn [map List.app];repeat (apply Forall_cons;[cbn [raw_cmd collect concatenate width];unfold stride;lia|]);constructor.
Qed.
Definition cost n w:=let k:=size_for n in let h:=scan_depth n in
 25*(500*(h+2)*(scan_depth (2^h)+2))+220+table_bound k w.
Lemma cost_limit n w top:let cs:=driver n w top in
 time cs<=cost n w /\effort cs<=(scan_depth (size_for n)+1)*(size_for n+1)*cost n w.
Proof.
 intros cs;set (xs:=sample n);set (k:=size_for n);assert (L:length xs=n) by (unfold xs,sample;apply repeat_length).
 assert (Size:stride xs=k) by (rewrite stride_size,L;reflexivity).
 destruct (erasure_charge xs) as [A B];destruct (rename_cost port (build xs)) as [E T];fold (erasure xs) in E,T.
 destruct (columns_charge xs) as [C D];destruct (table_charge k w top) as [G H].
 assert (S:lanes_out xs<=k) by (rewrite <-Size;unfold stride;lia).
 assert (R:rate xs=500*(scan_depth n+2)*(scan_depth (2^scan_depth n)+2)) by (unfold rate,capacity,rounds;now rewrite L).
 unfold cs,driver;fold xs k;unfold program;rewrite !(proj1 (append_charge _ _)),!(proj2 (append_charge _ _)),E,T;
 unfold cost;fold k;rewrite R in A,B;rewrite Size in D;split;nia.
Qed.
Theorem raw_arenas xs s w top:inputs xs s->let cs:=driver (length xs) w top in let z:=run cs s in
 meta xs z /\memory_image w top (physical_cells xs) (physical_widths xs) z /\Forall legal_stage (history cs s) /\
 forall p,p<60 \/(99<p<300) \/307<p->forall i,z p i=s p i.
Proof.
 intros Input cs z;set (a:=program xs);set (m:=run a s);set (t:=tables (stride xs) w top).
 assert (P:cs=a++t).
 { unfold cs,driver,a,t;rewrite (program_length (sample (length xs)) xs ltac:(unfold sample;now rewrite repeat_length));reflexivity. }
 destruct (run_arena xs s Input) as [A [L Keep]];fold a m in A,L,Keep.
 destruct (tables_image xs m w top A) as [J Im];fold t in J,Im.
 assert (Result:z=run t m) by (unfold z;rewrite P,run_app;reflexivity).
 rewrite Result;unfold t;split.
 - destruct A as [V [Pos [Ext Size]]];split.
   + intros f i I;rewrite tables_keep by (destruct f;cbn;lia);apply V,I.
   + split;[intro p;rewrite !tables_keep by lia;apply Pos|];split;[intro p;rewrite !tables_keep by lia;apply Ext|rewrite tables_keep by lia;exact Size].
 - split;[exact Im|];split;[rewrite P,history_app;apply Forall_app;split;assumption|].
   intros p H i;rewrite tables_keep by lia;apply Keep;lia.
Qed.
