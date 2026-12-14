From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RAMPlacement RAMFileLayout RAMFrameLanes RAMScopeLanes RAMDeclarations FileBindings
  RecordCodec RecordRequests PRAMScan PRAMProgram PRAMState PRAMRows RadixMachine FrameDriver MachineRun PRAMBatch
  PRAMDirectory PRAMDispatch RawIntervals ClosedTarget PRAMClassifier CompactRecords CompactScope.
Import ListNotations.

(** The directory stores no trees: its rows are product flags, physical
    field bases, and lengths read from the exclusive-end bank. *)
Definition tally_cmd n:=Command n 1 1 55 (Publish Lane (eqE (ReadAt LeftBank Lane) (Const (opcode entry)))).
Definition count_cmd n:=Command 1 55 55 46 (Publish Lane (beforeE (Const n))).
Definition statement_cmd n:=let p:=minusE (ReadAt LeftBank (Const 0)) (plusE Lane (Const 1)) in
  Command n 46 2 47 (Publish Lane (ReadAt RightBank (ReadAt RightBank (plusE p (Const 1))))).
Definition absent n (f:nat->nat) i:=if i<?n then f i else 0.
Lemma all_rows c m f:(forall i,i<width c->execute (incoming m c) i initialized (lane_program c)=(i,f i)) ->
  legal_stage (as_stage c m) /\forall i,transition c m (destination c) i=absent (width c) f i.
Proof.
  intro E;apply store_rows;intros i I;unfold absent;
    [rewrite (proj2 (Nat.ltb_lt _ _) I);auto|now rewrite (proj2 (Nat.ltb_ge _ _) I)].
Qed.
Lemma tally_value xs m:(forall i,m 1 i=tags xs i)->
 let n:=length xs in let c:=tally_cmd n in legal_stage (as_stage c m) /\
 RadixMachine.agrees n (transition c m 55) (entry_bit xs).
Proof. intros T n c;destruct (command_lane c m ltac:(intros;reflexivity)) as [L D];split;auto.
  intros i I;change (transition c m (destination c) i=entry_bit xs i);rewrite (D i I);
    change (Nat.b2n (m 1 i=?opcode entry)=entry_bit xs i);unfold entry_bit;now rewrite T. Qed.
Lemma count_value xs m:RadixMachine.agrees (length xs) (m 55) (entry_bit xs) ->
 let n:=length xs in let cs:=scan_commands n 55 (scan_depth n) in let s:=run cs m in let c:=count_cmd n in
 Forall legal_stage (history cs m) /\legal_stage (as_stage c s) /\transition c s 46 0=RAMScopeLanes.count xs.
Proof.
  intros V n cs s c;destruct (scan_linked n 55 (scan_depth n) m) as [A [L _]];fold cs s in A,L.
  destruct (command_lane c s ltac:(intros;reflexivity)) as [J D];split;[exact L|];split;[exact J|].
  change (transition c s (destination c) 0=RAMScopeLanes.count xs);rewrite (D 0 Nat.lt_0_1).
  cbn [c count_cmd lane_program execute snd];rewrite before_value with (v:=n) by reflexivity.
  change (before (s 55) n=PRAMScan.prefix (entry_bit xs) n).
  rewrite (before_same n (s 55) _ n A ltac:(lia)),scan_exclusive by lia;apply prefix_agrees;exact V.
Qed.
Lemma statement_value xs m: m 46 0=RAMScopeLanes.count xs ->(forall i,m 2 i=RAMFrameLanes.ends xs i) ->
 let n:=length xs in let c:=statement_cmd n in legal_stage (as_stage c m) /\
 forall i,transition c m 47 i=absent n (statement_address xs 0 (RAMScopeLanes.count xs)) i.
Proof.
  intros V E n c;apply all_rows;intros i I;cbn [c statement_cmd lane_program incoming execute eval minusE plusE calculate left_port right_port banks];
    rewrite V,!E,!Nat.add_1_r;reflexivity.
Qed.
Inductive feature:=flag|dom_start|cod_start|dom_len|cod_len.
Definition location xs j:=statement_address xs 0 (RAMScopeLanes.count xs) j.
Definition product xs j:=is_pi xs (location xs j).
Definition dom xs j:=S (location xs j).
Definition cod xs j:=RAMFrameLanes.ends xs (dom xs j).
Definition column_value xs f j:=if product xs j then match f with
  |flag=>1|dom_start=>dom xs j|cod_start=>cod xs j|dom_len=>cod xs j-dom xs j
  |cod_len=>if cod xs j=?0 then 0 else RAMFrameLanes.ends xs (cod xs j)-cod xs j end else 0.
Definition flag_cmd n:=Command n 47 1 48 (Publish Lane (eqE (ReadAt RightBank (ReadAt LeftBank Lane)) (Const (opcode rPi)))).
Definition first_cmd n:=Command n 48 47 49 (Publish Lane (Select (ReadAt LeftBank Lane) (plusE (ReadAt RightBank Lane) (Const 1)) (Const 0))).
Definition next_code (len:bool):=let p:=ReadAt LeftBank Lane in let q:=ReadAt RightBank p in Publish Lane
  (Select p (if len then minusE q p else q) (Const 0)).
Definition next_cmd n p dst len:=Command n p 2 dst (next_code len).
Definition sites_cmd n (inner:bool):=let k:=plusE Lane (Const 1) in Command n 1 3 (if inner then 53 else 54)
  (Publish Lane (Select (eqE (ReadAt LeftBank Lane) (Const (opcode (eUse 0))))
     (Select (eqE (ReadAt LeftBank k) (Const (opcode (eUse 0)))) (ReadAt RightBank (if inner then k else Lane)) (Const 0)) (Const 0))).
Lemma flag_value xs m:(forall i,m 1 i=tags xs i)->RadixMachine.agrees (length xs) (m 47) (location xs)->
 let c:=flag_cmd (length xs) in legal_stage (as_stage c m) /\forall i,transition c m 48 i=absent (length xs) (column_value xs flag) i.
Proof.
  intros T S c;apply all_rows;intros i I;cbn [c flag_cmd lane_program incoming execute eval eqE calculate left_port right_port banks];rewrite T,S by assumption.
  unfold column_value,product,is_pi;destruct (_=?_);reflexivity.
Qed.
Lemma first_value xs m:RadixMachine.agrees (length xs) (m 48) (column_value xs flag)->RadixMachine.agrees (length xs) (m 47) (location xs)->
 let c:=first_cmd (length xs) in legal_stage (as_stage c m) /\forall i,transition c m 49 i=absent (length xs) (column_value xs dom_start) i.
Proof.
  intros T S c;apply all_rows;intros i I;cbn [c first_cmd lane_program incoming execute eval plusE calculate left_port right_port banks];rewrite T,S by assumption.
  unfold column_value,dom;destruct (product xs i);cbn;now rewrite ?Nat.add_1_r.
Qed.
Lemma sites_value xs inner m:(forall i,m 1 i=tags xs i)->(forall i,m 3 i=args xs i) ->
 let c:=sites_cmd (length xs) inner in legal_stage (as_stage c m) /\forall i,transition c m (if inner then 53 else 54) i=
   absent (length xs) (fun j=>if inner then fst (site_at xs j) else snd (site_at xs j)) i.
Proof.
  intros T A c;destruct inner;apply all_rows;intros i I;cbn [c sites_cmd lane_program incoming execute eval plusE eqE calculate left_port right_port banks];
  rewrite !T,A,Nat.add_1_r;unfold site_at,tags,args,tag_at;change (child xs i 0) with (S i);
    destruct (nth_error xs i) as [[[t|] stop]|],(nth_error xs (S i)) as [[[u|] e]|];try destruct t;try destruct u;reflexivity.
Qed.
Lemma compute_next xs p dest f (len:bool) m : (forall i,m 2 i=RAMFrameLanes.ends xs i) ->
 RadixMachine.agrees (length xs) (m p) (column_value xs f)->
 let c:=next_cmd (length xs) p dest len in legal_stage (as_stage c m) /\forall i,
 transition c m dest i=absent (length xs) (fun j=>let u:=column_value xs f j in
   if u=?0 then 0 else if len then RAMFrameLanes.ends xs u-u else RAMFrameLanes.ends xs u) i.
Proof.
 intros M A c;apply all_rows;intros i I;destruct len;
 cbn [c next_cmd next_code lane_program incoming execute eval minusE calculate left_port right_port banks];rewrite A,M by assumption;reflexivity.
Qed.
Lemma on_end xs (f:feature) len next:
 (f=dom_start /\len=false /\next=cod_start) \/ (f=dom_start /\len=true /\ next=dom_len) \/
 (f=cod_start /\len=true /\next=cod_len)->forall j,
  (let u:=column_value xs f j in if u=?0 then 0 else if len then RAMFrameLanes.ends xs u-u else RAMFrameLanes.ends xs u)=column_value xs next j.
Proof.
 intros [[-> [-> ->]]|[[-> [-> ->]]|[-> [-> ->]]]] j;unfold column_value,cod,dom;destruct (product xs j);reflexivity.
Qed.
Definition output_table xs k:=match k with
 |47=>location xs |48=>column_value xs flag |49=>column_value xs dom_start |50=>column_value xs cod_start
 |51=>column_value xs dom_len |52=>column_value xs cod_len |53=>fun j=>fst (site_at xs j)|54=>fun j=>snd (site_at xs j)
 |_=>fun _=>0 end.
Definition instruction n k:=match k with
 |47=>statement_cmd n |48=>flag_cmd n |49=>first_cmd n |50=>next_cmd n 49 50 false
 |51=>next_cmd n 49 51 true |52=>next_cmd n 50 52 true |53=>sites_cmd n true|_=>sites_cmd n false end.
Definition prefix_ok xs m k:=(forall i,m 1 i=tags xs i) /\(forall i,m 2 i=RAMFrameLanes.ends xs i) /\
 (forall i,m 3 i=args xs i) /\m 46 0=RAMScopeLanes.count xs /\
 forall t,47<=t<k->forall i,m t i=absent (length xs) (output_table xs t) i.
Lemma on_input n f g:(forall i,f i=absent n g i)->RadixMachine.agrees n f g.
Proof. intros E i I;rewrite E;unfold absent;now rewrite (proj2 (Nat.ltb_lt _ _) I). Qed.
Lemma after_one xs m k:47<=k<55 ->prefix_ok xs m k ->
 let c:=instruction (length xs) k in legal_stage (as_stage c m) /\forall i,transition c m k i=absent (length xs) (output_table xs k) i.
Proof.
 intros K [T [E [A [G V]]]];assert (I:In k (seq 47 8)) by (apply in_seq;lia).
 cbn in I;repeat (destruct I as [I|I];[subst k;shelve|]);contradiction.
 Unshelve.
 - exact (statement_value xs m G E).
 - apply flag_value;auto;apply on_input,(V 47);lia.
 - apply first_value;apply on_input;[apply (V 48)|apply (V 47)];lia.
 - destruct (compute_next xs 49 50 dom_start false m E (on_input _ _ _ (V 49 ltac:(lia)))) as [L D].
   split;[exact L|];intros i;cbn [instruction output_table];rewrite (D i);unfold absent;destruct (_<?_);[exact (on_end xs dom_start false cod_start ltac:(tauto || auto 6) i)|reflexivity].
 - destruct (compute_next xs 49 51 dom_start true m E (on_input _ _ _ (V 49 ltac:(lia)))) as [L D].
   split;[exact L|];intros i;cbn [instruction output_table];rewrite (D i);unfold absent;destruct (_<?_);[exact (on_end xs dom_start true dom_len ltac:(tauto || auto 6) i)|reflexivity].
 - destruct (compute_next xs 50 52 cod_start true m E (on_input _ _ _ (V 50 ltac:(lia)))) as [L D].
   split;[exact L|];intros i;cbn [instruction output_table];rewrite (D i);unfold absent;destruct (_<?_);[exact (on_end xs cod_start true cod_len ltac:(tauto || auto 6) i)|reflexivity].
 - exact (sites_value xs true m T A).
 - exact (sites_value xs false m T A).
Qed.
Lemma target_port n k:47<=k<55->destination (instruction n k)=k.
Proof. intros K;assert (I:In k (seq 47 8)) by (apply in_seq;lia);cbn in I;intuition subst;reflexivity. Qed.
Lemma rest_program xs cnt :forall k m,47<=k->k+cnt<=55 ->prefix_ok xs m k ->
 let cs:=map (instruction (length xs)) (seq k cnt) in Forall legal_stage (history cs m) /\prefix_ok xs (run cs m) (k+cnt).
Proof.
 induction cnt;intros k m A B V cs;[rewrite Nat.add_0_r;split;[constructor|exact V]|].
 set (c:=instruction (length xs) k);set (m0:=transition c m).
 destruct (after_one xs m k ltac:(lia) V) as [L O];fold c m0 in L,O.
 assert (N:prefix_ok xs m0 (S k)).
 { destruct V as [T [E [A0 [G F]]]];assert (J:forall t,t<>k ->forall i,m0 t i=m t i)
    by (intros t K;apply untouched;unfold c;rewrite target_port by lia;exact K).
   split;[intros i;rewrite J by lia;apply T|];split;[intros i;rewrite J by lia;apply E|];split;[intros i;rewrite J by lia;apply A0|].
   split;[rewrite J by lia;exact G|];intros t H i;destruct (Nat.eq_dec t k) as [->|K];[apply O|rewrite J by assumption;apply F;lia]. }
 destruct (IHcnt (S k) m0 ltac:(lia) ltac:(lia) N) as [L' V'];split;[constructor;assumption|].
 replace (k+S cnt) with (S k+cnt) by lia;exact V'.
Qed.
Definition directory_program n:=tally_cmd n::scan_commands n 55 (scan_depth n)++count_cmd n::map (instruction n) (seq 47 8).
Lemma instruction_price n k:47<=k<55 ->width (instruction n k)=n /\budget (lane_program (instruction n k))<=40.
Proof.
 intros K;assert (I:In k (seq 47 8)) by (apply in_seq;lia);cbn in I;repeat (destruct I as [I|I];[subst k;shelve|]);contradiction.
 Unshelve. all: split;[reflexivity|vm_compute;lia].
Qed.
Lemma remaining_charge n ks:Forall (fun k=>47<=k<55) ks ->
 let cs:=map (instruction n) ks in effort cs<=length ks*(40*n) /\time cs<=length ks*40.
Proof.
 induction 1;intro cs;[cbn;lia|];unfold cs;cbn [length map time effort];destruct (instruction_price n x H) as [W B];
 cbv zeta in IHForall;rewrite W;cbn [Nat.mul];nia.
Qed.
Theorem directory_execute xs m : (forall i,m 1 i=tags xs i)->(forall i,m 2 i=RAMFrameLanes.ends xs i)->(forall i,m 3 i=args xs i)->
 let n:=length xs in let cs:=directory_program n in let h:=scan_depth n in let z:=run cs m in
 prefix_ok xs z 55 /\Forall legal_stage (history cs m) /\effort cs<=(n+1)*(350+16*h) /\time cs<=350+16*h.
Proof.
 intros T E A n cs h z;set (a:=tally_cmd n);set (m0:=transition a m);set (sc:=scan_commands n 55 h);
 set (m1:=run sc m0);set (b:=count_cmd n);set (m2:=transition b m1);set (rs:=map (instruction n) (seq 47 8)).
 destruct (tally_value xs m T) as [L P];fold n a m0 in L,P.
 destruct (count_value xs m0 P) as [U [J K]];fold n h sc m1 b m2 in U,J,K.
 assert (keep:forall p, p<>55 ->p<>46 ->forall i,m2 p i=m p i).
 { intros p N B i;unfold m2,m1,m0,sc;rewrite untouched by exact B;rewrite other_scans by auto;apply untouched;exact N. }
 assert (Base:prefix_ok xs m2 47).
 { split;[intros i;rewrite keep by lia;apply T|];split;[intros i;rewrite keep by lia;apply E|];split;[intros i;rewrite keep by lia;apply A|].
   split;[exact K|intros;lia]. }
 destruct (rest_program xs 8 47 m2 ltac:(lia) ltac:(lia) Base) as [LR Z];fold n rs in LR,Z.
 assert (C:cs=a::sc++b::rs) by reflexivity.
 split;[unfold z;rewrite C;cbn [run];rewrite run_app;exact Z|];split.
 - rewrite C;cbn [history];fold m0;constructor;[exact L|];rewrite history_app;fold m1;apply Forall_app;split;[exact U|constructor;[exact J|exact LR]].
 - rewrite C;cbn [time effort];pose proof (append_charge sc (b::rs)).
   pose proof (remaining_charge n (seq 47 8) ltac:(apply Forall_forall;intros j R;apply in_seq in R;lia)) as X;cbv zeta in X;fold rs in X;rewrite length_seq in X.
   pose proof (scan_charge n 55 h) as F;fold sc in F;cbn [time effort a b tally_cmd count_cmd width lane_program budget expression_bound eqE beforeE minusE Nat.add] in *;nia.
Qed.
Definition directory_word (f:feature) (entry:option product_fields):=match entry with
 |None=>0 | Some v=>match f with flag=>1|dom_start=>domain_start v|cod_start=>body_start v
                    |dom_len=>size (domain v)|cod_len=>size (codomain v) end end.
Lemma raw_here xs p t:RAMPlacement.placed xs p (raw_node t)->raw_address xs p=p.
Proof. intros X;unfold raw_address;rewrite (known_tag _ _ _ X);destruct (kind_eq _ _);[reflexivity|exfalso;apply n;apply (proj1 (raw_form t))]. Qed.
Theorem directory_row xs lib j f:CompactRecords.represents xs lib->j<CompactScope.entries lib ->
 column_value xs f j=directory_word f (PRAMDirectory.row xs (declared xs lib) j).
Proof.
 intros X J;set (D:=declared xs lib);pose proof (global_position _ _ X j J) as G;fold D in G.
 assert (Pos:location xs j=statement_pos D j) by (unfold location;rewrite (file_count _ _ X);reflexivity).
 unfold column_value,product;rewrite Pos;destruct (is_pi xs (statement_pos D j)) eqn:K.
 - destruct (identifies_product _ _ _ _ G K) as [A [B H]];rewrite H in G.
   destruct (product_row _ _ _ _ _ G) as [U [V O]];rewrite O,(raw_here _ _ _ U),(raw_here _ _ _ V).
   change (child xs (statement_pos D j) 0) with (S (statement_pos D j)) in U,V |- *.
   change (child xs (statement_pos D j) 1) with (RAMFrameLanes.ends xs (S (statement_pos D j))) in U,V |- *.
   pose proof (located_end _ _ _ U) as U0;pose proof (located_end _ _ _ V) as V0;rewrite !raw_length in U0,V0.
   unfold cod,dom;rewrite Pos;destruct f;cbn [directory_word domain_start body_start domain codomain];try reflexivity.
   + lia.
   + rewrite (proj2 (Nat.eqb_neq (RAMFrameLanes.ends xs (S (statement_pos D j))) 0) ltac:(lia));lia.
 - unfold PRAMDirectory.row;rewrite K;reflexivity.
Qed.
