From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RecordCodec RecordRequests FrameDriver RAMFrameLanes RAMScopeFields
 RAMEraseRegion RAMEraseStorage RAMErasePacking RAMEraseScan RAMEraseColumns RAMEraseProgram RAMEraseBudget PRAMInputBounds
 RAMForestProgram RAMForestDriver RAMForestDirectory RawIntervals OperandArena Intervals ClosedTarget PRAMScan PRAMProgram
 PRAMState PRAMRows PRAMNames PRAMDispatch PRAMClassifier MachineRun MachinePorts BankLayout RadixMachine RankBlocks.
Import ListNotations.

(** The erasure jobs read the decoded inputs and the prepared lexical
    columns directly. Only the scratch and result ports are relocated. *)
Definition port k:=match k with 0=>1|1=>3|2=>2|3=>41|4=>42|_=>60+k end.
Lemma inject p q:port p=port q->p=q.
Proof. destruct p as [|[|[|[|[|p]]]]],q as [|[|[|[|[|q]]]]];cbn [port];lia. Qed.
Definition stride xs:=S (length xs)+lanes_out xs.
Definition raw_value f xs i:=match f with
 |tokens=>token_word (fst (nth i (raw_cells xs) (rank_token 0,0)))
 |depths=>snd (nth i (raw_cells xs) (rank_token 0,0))
 |RAMEraseColumns.sizes=>nth i (raw_sizes xs) 1 end.
Definition word_raw:=let a:=Calc Times (Const 4) (ReadAt RightBank Lane) in let t:=ReadAt LeftBank Lane in
 Select (eqE t (Const 8)) a (Select (eqE t (Const 9)) (plusE a (Const 2))
  (Select (eqE t (Const 10)) (plusE a (Const 1)) (Select (eqE t (Const 11)) (Const 3)
   (Select (eqE t (Const 12)) (Const 7) (Select (eqE t (Const 13)) (Const 11) (Const 0)))))).
Definition raw_cmd n f:=match f with
 |tokens=>Command (S n) 1 3 60 (Publish Lane word_raw)
 |depths=>Command (S n) 1 41 61 (Publish Lane (Select (ReadAt LeftBank Lane) (ReadAt RightBank Lane) (Const 0)))
 |RAMEraseColumns.sizes=>Command (S n) 2 2 62 (Publish Lane (Select (ltE Lane (Const n)) (minusE (ReadAt LeftBank Lane) Lane) (Const 1))) end.
Lemma raw_nth xs i:i<length xs->nth i (raw_cells xs) (rank_token 0,0)=RawIntervals.cell xs i /\nth i (raw_sizes xs) 1=span_at xs i.
Proof. intro I;unfold raw_cells,raw_sizes;rewrite !app_nth1 by (rewrite length_map,length_seq;assumption).
 split;[rewrite (nth_indep _ _ (RawIntervals.cell xs 0)) by (rewrite length_map,length_seq;assumption)
 |rewrite (nth_indep _ _ (span_at xs 0)) by (rewrite length_map,length_seq;assumption)];
 rewrite map_nth,seq_nth by assumption;reflexivity. Qed.
Lemma sentinel xs:nth (length xs) (raw_cells xs) (rank_token 0,0)=(rank_token 0,0) /\nth (length xs) (raw_sizes xs) 1=1.
Proof. unfold raw_cells,raw_sizes;rewrite !app_nth2 by (rewrite length_map,length_seq;lia);rewrite !length_map,!length_seq,!Nat.sub_diag;auto. Qed.
Definition raw_inputs xs m:=decoded xs m /\ RadixMachine.agrees (length xs) (m 41) (current_h xs).
Lemma raw_effect xs f m:raw_inputs xs m->let n:=length xs in let c:=raw_cmd n f in
 legal_stage (as_stage c m) /\RadixMachine.agrees (S n) (transition c m (field_port f 60)) (raw_value f xs).
Proof.
 intros [[T [E A]] Depth] n c.
 destruct (command_lane c m ltac:(destruct f;intros;reflexivity)) as [L D];split;[exact L|].
 intros i I;destruct (Nat.lt_ge_cases i n) as [K|K].
 - destruct (raw_nth xs i K) as [C S];destruct f;change (field_port _ 60) with (destination c);rewrite (D i I);
   unfold raw_value;rewrite ?C,?S;cbn [c raw_cmd word_raw incoming lane_program execute snd eval plusE ltE eqE minusE calculate left_port right_port banks];
   rewrite ?T,?E,?A,?(proj2 (Nat.ltb_lt i n) K);cbn [Nat.eqb Nat.b2n].
   + unfold RawIntervals.cell,args,tag_at,tags;destruct (nth_error xs i) as [[[t|] stop]|];[destruct t| |];reflexivity.
   + rewrite (Depth i K);unfold RawIntervals.cell,tag_at,tags;destruct (nth_error xs i) as [[[t|] stop]|];[destruct t| |];reflexivity.
   + reflexivity.
 - assert (Z:i=length xs) by (change (S n) with (S (length xs)) in I;unfold n in K;lia);subst i.
   destruct (sentinel xs) as [C S];destruct f;change (field_port _ 60) with (destination c);rewrite (D _ I);
     unfold raw_value;rewrite ?C,?S;cbn [c raw_cmd word_raw incoming lane_program execute snd eval plusE ltE eqE minusE calculate left_port right_port banks];
     rewrite ?T,?E,?A;unfold tags;rewrite ?(proj2 (nth_error_None xs (length xs)) ltac:(lia));unfold n;rewrite ?Nat.ltb_irrefl;reflexivity.
Qed.
Definition physical_cells xs:=raw_cells xs++cells xs.
Definition physical_widths xs:=raw_sizes xs++RAMEraseStorage.widths xs.
Definition result_value f xs i:=match f with
 |tokens=>token_word (fst (nth i (physical_cells xs) (rank_token 0,0)))
 |depths=>snd (nth i (physical_cells xs) (rank_token 0,0))
 |RAMEraseColumns.sizes=>nth i (physical_widths xs) 1 end.
Lemma sizes_count xs:length (RAMEraseStorage.widths xs)=lanes_out xs.
Proof.
 pose proof (erased_cell_count xs);unfold RAMEraseStorage.widths,cells,cell_data in *;rewrite length_app in *;
 cbn [length] in *;rewrite !repeat_length in *;rewrite aligns;exact H.
Qed.
Lemma stride_correct xs:length (physical_cells xs)=stride xs /\length (physical_widths xs)=stride xs.
Proof.
 unfold physical_cells,physical_widths,stride;rewrite !length_app,prefix_size,erased_cell_count,sizes_count;
 unfold raw_sizes;rewrite length_app,length_map,length_seq;cbn [length];unfold lanes_out;split;lia.
Qed.
Lemma result_split xs f j:result_value f xs j=
 if j<?S (length xs) then raw_value f xs j else dense_field f xs (j-S(length xs)).
Proof.
 rewrite materialized;unfold result_value,raw_value,physical_cells,physical_widths;
 assert (A:length (raw_cells xs)=S (length xs)) by (rewrite prefix_size;lia);
 assert (B:length (raw_sizes xs)=S (length xs)) by (unfold raw_sizes;rewrite length_app,length_map,length_seq;cbn;lia).
 destruct f;destruct (Nat.ltb_spec0 j (S (length xs)));[rewrite app_nth1 by lia|rewrite app_nth2 by lia;rewrite A|
 rewrite app_nth1 by lia|rewrite app_nth2 by lia;rewrite A|rewrite app_nth1 by lia|rewrite app_nth2 by lia;rewrite B];reflexivity.
Qed.
Definition collect xs f:=concatenate (S (length xs)) (lanes_out xs) (field_port f 60) 0 (port (field_port f 27)) 0 (field_port f 96).
Lemma collect_effect xs f m:RadixMachine.agrees (S (length xs)) (m (field_port f 60)) (raw_value f xs)->
 RadixMachine.agrees (lanes_out xs) (m (port (field_port f 27))) (dense_field f xs)->
 let c:=collect xs f in legal_stage (as_stage c m) /\RadixMachine.agrees (stride xs) (transition c m (field_port f 96)) (result_value f xs).
Proof.
 intros R E c;destruct (concatenate_effect (S (length xs)) (lanes_out xs) (field_port f 60) 0 (port (field_port f 27)) 0 (field_port f 96) m) as [L [Left [Right _]]];split;[exact L|].
 intros i I;rewrite result_split;set (s:=S (length xs));destruct (Nat.ltb_spec0 i s) as [K|K].
 - transitivity (m (field_port f 60) i);[apply Left;exact K|apply R;exact K].
 - replace i with (s+(i-s)) at 1 by lia;transitivity (m (port (field_port f 27)) (i-s));[apply Right|apply E];unfold stride in I;fold s in I;lia.
Qed.
Definition erasure xs:=map (MachinePorts.rename port) (build xs).
Definition fields:=[tokens;depths;RAMEraseColumns.sizes].
Definition finish xs:=[Command 1 68 68 63 (Publish Lane (ReadAt LeftBank (Const (capacity xs-1))));
 Command 1 0 0 99 (Publish Lane (Const (stride xs)))].
Definition columns xs:=map (raw_cmd (length xs)) fields++map (collect xs) fields++finish xs.
Definition inputs xs m:=raw_inputs xs m /\ RadixMachine.agrees (length xs) (m 42) (RAMEraseRegion.owner xs).
Lemma forest_inputs xs m:forest_view xs m->inputs xs m.
Proof. intro F;split;[split;[now apply to_decoded|exact (F 10 ltac:(lia))]|exact (F 6 ltac:(lia))]. Qed.
Lemma input_ready xs m:inputs xs m->RAMEraseProgram.prepared xs (fun p=>m (port p)) 5.
Proof.
 intros [[[T [E A]] D] O] p P;destruct p as [|[|[|[|[|p]]]]];try lia;intros i I.
 - apply T.
 - change (m 3 i=field_input tokens xs i);rewrite A;unfold args,field_input,tag_at;destruct (nth_error xs i) as [[[t|] e]|];reflexivity.
 - apply E.
 - apply D;exact I.
 - apply O;exact I.
Qed.
Definition installed xs m:=RAMEraseProgram.prepared xs (fun p=>m (port p)) 30.
Lemma erasure_install xs m:inputs xs m->let cs:=erasure xs in
 installed xs (run cs m) /\Forall legal_stage (history cs m) /\
 effort cs<=lanes_out xs*(25*rate xs) /\time cs<=25*rate xs.
Proof.
 intro A;set (s:=fun p=>m (port p):bank);destruct (erased_banks xs s (input_ready _ _ A)) as [B [L _]].
 destruct (relocated port inject (build xs) s m ltac:(intros p i;reflexivity)) as [M J].
 unfold erasure;cbn zeta;split;[intros p P i I;rewrite M;apply B;assumption|];split;[now apply J|].
 destruct (rename_cost port (build xs)) as [E T];rewrite E,T;apply erasure_charge.
Qed.
Lemma counters xs m:installed xs m->RadixMachine.agrees (length xs) (m 75) (position xs) /\
 RadixMachine.agrees (length xs) (m 78) (extent xs) /\m 68 (capacity xs-1)=prefix_at xs (capacity xs).
Proof.
 intro M;split;[exact (M 15 ltac:(lia))|];split;[exact (M 18 ltac:(lia))|].
 assert (C:0<capacity xs) by (apply Nat.neq_0_lt_0,Nat.pow_nonzero;lia).
 transitivity (scanned xs (capacity xs-1));[exact (M 8 ltac:(lia) (capacity xs-1) ltac:(change (capacity xs-1<capacity xs);lia))|].
 unfold scanned;rewrite starts_correct;f_equal;lia.
Qed.
Lemma position_out xs p:length xs<=p->position xs p=prefix_at xs (capacity xs) /\extent xs p=1.
Proof. intro I;assert (Z:valid xs p=false) by (unfold valid,tag_at;rewrite (proj2 (nth_error_None xs p) I);reflexivity).
 unfold extent,position;rewrite Z;auto. Qed.
Lemma write_range xs c:In c (build xs)->5<=destination c<=30.
Proof.
 intros I;unfold build in I;apply in_flat_map in I as [k [K C]];apply in_seq in K.
 assert (K1:5<=k<30) by lia.
 split;[eapply Nat.le_trans;[exact (proj1 K1)|exact (proj1 (Forall_forall _ _) (recipe_writes xs k K1) c C)]|].
 assert (Scan:forall n k p,p<=30->Forall (fun c=>destination c<=30) (scan_commands n p k)).
 { intros n h p P;eapply Forall_impl;[|apply scan_one];cbn;lia. }
 assert (Sort:forall n h,Forall (fun c=>destination c<=30) (sorting n 6 30 h)).
 { intros n h;induction h;[constructor|cbn [sorting];apply Forall_app;split;[exact IHh|]].
   unfold partition_pass;constructor;[reflexivity|];apply Forall_app;split;[apply Scan;lia|constructor;[cbn;lia|constructor]]. }
 assert (J:In k (seq 5 25)) by (apply in_seq;lia);cbn in J;repeat (destruct J as [J|J];[subst k;clear K;shelve|]);contradiction.
 Unshelve.
 all: refine ((proj1 (Forall_forall (fun c=>destination c<=30) _)) _ c C);clear C.
 all:try solve [repeat (apply Forall_cons;[cbn;lia|]);apply Forall_nil].
 - constructor;[cbn;lia|apply Sort].
 - constructor;[cbn;lia|apply Scan;lia].
Qed.
Lemma erasure_keeps xs m p:(p<65 \/90<p)->forall i,run (erasure xs) m p i=m p i.
Proof.
 intro P;apply prefix_retained,Forall_forall;intros c C;unfold erasure in C;apply in_map_iff in C as [d [<- D]].
 change (port (destination d)<>p);pose proof (write_range xs d D);destruct (destination d) as [|[|[|[|[|j]]]]];cbn [port];lia.
Qed.
Lemma raw_after xs m:inputs xs m->raw_inputs xs (run (erasure xs) m).
Proof. intros [[[T [E A]] H] O];split;[split;[intro i;rewrite erasure_keeps by lia;apply T| ];split;intro i;rewrite erasure_keeps by lia;auto|].
 intros i I;rewrite erasure_keeps by lia;apply H,I. Qed.

(** Three independent lanes groups write fixed output banks. Their input
    columns are disjoint from all three destinations. *)
Definition unchanged (ps:list nat) (a b:store):=forall p,~In p ps->forall i,b p i=a p i.
Lemma triple_fields n (f:field->command) (P:store->Prop) (val:field->bank) w m:
 (forall t,destination (f t)=field_port t n) ->
 (forall t s,P s->P (transition (f t) s)) ->
 (forall t s,P s->legal_stage (as_stage (f t) s) /\RadixMachine.agrees w (transition (f t) s (field_port t n)) (val t)) ->
 P m->let cs:=map f fields in let z:=run cs m in
 Forall legal_stage (history cs m) /\(forall t,RadixMachine.agrees w (z (field_port t n)) (val t)) /\
 unchanged [n;S n;S (S n)] m z.
Proof.
 intros D Keep Act Input cs z;set (s:=transition (f tokens) m);set (t:=transition (f depths) s).
 destruct (Act tokens m Input) as [A V];fold s in V.
 pose proof (Keep tokens m Input) as P1;fold s in P1.
 destruct (Act depths s P1) as [B W];fold t in W.
 destruct (Act RAMEraseColumns.sizes t (Keep depths s P1)) as [C X].
 split;[change (Forall legal_stage [as_stage (f tokens) m;as_stage (f depths) s;as_stage (f RAMEraseColumns.sizes) t]);constructor;[exact A|constructor;[exact B|constructor;[exact C|constructor]]]|].
 change z with (transition (f RAMEraseColumns.sizes) t).
 split.
 - intros [] i I.
   + rewrite untouched by (rewrite D;cbn;lia);unfold t;rewrite untouched by (rewrite D;cbn;lia);apply V,I.
   + rewrite untouched by (rewrite D;cbn;lia);apply W,I.
   + apply X,I.
 - intros p N i;unfold t,s;repeat rewrite untouched by (rewrite D;cbn in *;intuition);reflexivity.
Qed.
Lemma raw_group xs m:raw_inputs xs m->let cs:=map (raw_cmd (length xs)) fields in let z:=run cs m in
 Forall legal_stage (history cs m) /\(forall f,RadixMachine.agrees (S(length xs)) (z (field_port f 60)) (raw_value f xs)) /\
 unchanged [60;61;62] m z.
Proof.
 intros M;apply (triple_fields 60 _ (raw_inputs xs));try exact M.
 - intros [];reflexivity.
 - intros f s [[T [E A]] H];destruct f;unfold raw_inputs,decoded;repeat split;intros i;rewrite untouched by discriminate;auto.
 - intros;apply raw_effect;assumption.
Qed.
Definition collect_inputs xs s:=forall f,RadixMachine.agrees (S (length xs)) (s (field_port f 60)) (raw_value f xs) /\
 RadixMachine.agrees (lanes_out xs) (s (port (field_port f 27))) (dense_field f xs).
Lemma combined_group xs m:collect_inputs xs m->let cs:=map (collect xs) fields in let z:=run cs m in
 Forall legal_stage (history cs m) /\(forall f,RadixMachine.agrees (stride xs) (z (field_port f 96)) (result_value f xs)) /\
 unchanged [96;97;98] m z.
Proof.
 intro M;apply (triple_fields 96 _ (collect_inputs xs));try exact M.
 - intros [];reflexivity.
 - intros f s Inp t;destruct (Inp t) as [R E];split;intros i I;rewrite untouched by (destruct f,t;discriminate);auto.
 - intros f s I;destruct (I f) as [R E];apply collect_effect;assumption.
Qed.
Lemma finished xs m:let cs:=finish xs in let z:=run cs m in
 Forall legal_stage (history cs m) /\z 63 0=m 68 (capacity xs-1) /\z 99 0=stride xs /\
 unchanged [63;99] m z.
Proof.
 intros cs z;set (a:=Command 1 68 68 63 (Publish Lane (ReadAt LeftBank (Const (capacity xs-1))))).
 set (b:=Command 1 0 0 99 (Publish Lane (Const (stride xs)))).
 destruct (command_lane a m ltac:(intros;reflexivity)) as [L A].
 destruct (command_lane b (transition a m) ltac:(intros;reflexivity)) as [J B].
 change z with (transition b (transition a m)).
 split;[change (Forall legal_stage [as_stage a m;as_stage b (transition a m)]);constructor;[exact L|constructor;[exact J|constructor]]|].
 split;[rewrite untouched by discriminate;exact (A 0 (Nat.lt_0_succ _))|].
 split;[exact (B 0 (Nat.lt_0_succ _))|intros p P i;rewrite !untouched by (cbn in P;cbn [a b destination];lia);reflexivity].
Qed.
Definition program xs:=erasure xs++columns xs.
Definition meta xs s:=(forall f,RadixMachine.agrees (stride xs) (s (field_port f 96)) (result_value f xs)) /\
 (forall p,(if p<?length xs then s 75 p else s 63 0)=position xs p) /\
 (forall p,(if p<?length xs then s 78 p else 1)=extent xs p) /\s 99 0=stride xs.
Lemma run_arena xs m:inputs xs m->let cs:=program xs in let z:=run cs m in
 meta xs z /\Forall legal_stage (history cs m) /\
 forall p,p<60 \/99<p->forall i,z p i=m p i.
Proof.
 intro Input;intros cs z;set (er:=erasure xs);set (s:=run er m);set (raw:=map (raw_cmd (length xs)) fields);
 set (a:=run raw s);set (combined:=map (collect xs) fields);set (b:=run combined a).
 destruct (erasure_install xs m Input) as [Installed [EL _]];fold er s in Installed,EL.
 destruct (counters xs s Installed) as [Pos [Ext Sent]].
 destruct (raw_group xs s (raw_after xs m Input)) as [RL [R RK]];fold raw a in RL,R,RK.
 assert (Joined:collect_inputs xs a).
 { intros f;split;[apply R|];intros i I;rewrite RK by (destruct f;cbn;intuition discriminate).
   exact (output_field xs (fun p=>s (port p)) f Installed i I). }
 destruct (combined_group xs a Joined) as [CL [Values CK]];fold combined b in CL,Values,CK.
 destruct (finished xs b) as [FL [Z [Stride FK]]].
 assert (Proc:cs=er++raw++combined++finish xs) by reflexivity.
 assert (Out:z=run (finish xs) b) by (unfold z;rewrite Proc,!run_app;reflexivity).
 rewrite Out;split.
 - split;[intros f i I;rewrite FK by (destruct f;cbn;intuition discriminate);apply Values,I|].
   assert (Keep:forall p,65<=p<=90->forall i,run (finish xs) b p i=s p i).
   { intros p P i;rewrite FK,CK,RK by (cbn;lia);reflexivity. }
   split;[intro p;destruct (Nat.ltb_spec0 p (length xs)) as [P|P];[rewrite Keep by lia;apply Pos,P|
    rewrite Z,CK,RK by (cbn;lia);rewrite Sent;now rewrite (proj1 (position_out xs p ltac:(lia)))]|].
   split;[intro p;destruct (Nat.ltb_spec0 p (length xs)) as [P|P];[rewrite Keep by lia;apply Ext,P|
    symmetry;exact (proj2 (position_out xs p ltac:(lia)))]|exact Stride].
 - split;[rewrite Proc,!history_app;fold s a b;rewrite !Forall_app;intuition|].
   intros p P i;rewrite FK,CK,RK by (cbn;lia);unfold s,er;rewrite erasure_keeps by lia;reflexivity.
Qed.
