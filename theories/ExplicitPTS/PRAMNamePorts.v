From Stdlib Require Import Arith.PeanoNat List Bool Lia Sorting.Permutation.
From PTSrk.ExplicitPTS Require Import Intervals PRAMScan PRAMRadix PRAMNames PRAMProgram PRAMState PRAMTables PRAMViews
  MachineRun BankLayout RadixMachine RankBlocks RankCost.
Import ListNotations.

(** The next doubling level gets its keys from the preceding name column.
    The shared output table is indexed by level and offset. All ports,
    addresses and widths below depend only on the input array size. *)
Definition copy n src dst:=Command n src src dst (Publish Lane (ReadAt LeftBank Lane)).
Definition probe_cmd n:=Command n 0 1 3 (search_program n).
Definition compress n w:=copy n 0 1::sorting n 1 2 w++[copy n 1 1;probe_cmd n].
Lemma copied n s d m:let c:=copy n s d in legal_stage (as_stage c m) /\forall i,
 transition c m d i=if i<?n then m s i else 0.
Proof.
  intro c;destruct (command_lane c m ltac:(intros;reflexivity)) as [L A];split;auto;intro i;destruct (Nat.ltb_spec i n) as [I|I].
  - exact (A i I).
  - exact (MachineRun.outside c m L i I).
Qed.
Lemma sort_preserves n w p q r:r<>p->r<>q->Forall (fun c=>destination c<>r) (sorting n p q w).
Proof.
  intros P Q;induction w;cbn [sorting];[constructor|];apply Forall_app;split;auto;unfold partition_pass;constructor;[cbn;congruence|].
  apply Forall_app;split;[|repeat constructor;cbn;congruence]. generalize (scan_depth n);intro k;induction k;cbn [scan_commands];
    [constructor|apply Forall_app;split;auto;repeat constructor;cbn;congruence].
Qed.
Lemma array_outside xs i:length xs<=i->array xs i=0.
Proof. unfold array;apply nth_overflow. Qed.
Lemma complete n p d m xs:n=length xs->RadixMachine.agrees n (m p) (array xs)->
 forall i,transition (copy n p d) m d i=array xs i.
Proof. intros -> A i;rewrite (proj2 (copied _ _ _ _) i);destruct (Nat.ltb_spec i (length xs));[apply A|symmetry;apply array_outside];assumption. Qed.
Lemma probe_ports n w xs m:n=length xs->RadixMachine.agrees n (m 0) (array xs)->
 (forall i,m 1 i=array (radix w xs) i)->let c:=probe_cmd n in
 legal_stage (as_stage c m) /\ forall i,transition c m 3 i=array (compressed w xs) i.
Proof.
  intros -> L R c;set (s:=search_stage w xs).
  destruct (implements c m s (search_stage_legal _ _) eq_refl) as [A B].
  { intros i I;unfold s,c,write_at;cbn [search_stage probe_cmd incoming left_port right_port lane_program local inputs search_program execute eval banks].
    rewrite (L i I);set (rho:=setreg _ _ _).
    rewrite (execute_same (banks (m 0) (m 1)) (banks (m 0) (array (radix w xs))) _ _ _ ltac:(intros [|] j;[reflexivity|apply R])).
    rewrite !search_correct with (sorted:=radix w xs) by reflexivity;reflexivity. }
  split;[exact A|];intro i;destruct (Nat.lt_ge_cases i (length xs));[now apply B|].
  change (transition c m (destination c) i=array (compressed w xs) i);rewrite (MachineRun.outside c m A i H) ;rewrite array_outside by (now rewrite compressed_length);reflexivity.
Qed.
Lemma compress_run w xs m:let n:=length xs in RadixMachine.agrees n (m 0) (array xs)->
 let cs:=compress n w in let final:=run cs m in
 Forall legal_stage (history cs m) /\(forall i,final 3 i=array (compressed w xs) i).
Proof.
  intros n Keys cs final;set (c:=copy n 0 1);set (first:=transition c m);set (sc:=sorting n 1 2 w);
  set (second:=run sc first);set (d:=copy n 1 1);set (third:=transition d second).
  destruct (copied n 0 1 m) as [LC E];fold c first in E,LC.
  destruct (radix_run 1 2 w xs first ltac:(discriminate) ltac:(intros i I;fold n in I;rewrite E,(proj2 (Nat.ltb_lt _ _) I);now apply Keys))
    as [Sorted [LS _]];fold n sc second in Sorted,LS.
  assert (Clean:forall i,third 1 i=array (radix w xs) i) by
    (apply complete;[unfold n;now apply Permutation_length,radix_permutation|exact Sorted]).
  pose proof (proj1 (copied n 1 1 second)) as LD;fold d in LD.
  assert (Keep:RadixMachine.agrees n (third 0) (array xs)).
  { intros i I;unfold third,d;rewrite untouched by discriminate;unfold second,sc;rewrite prefix_retained by (apply sort_preserves;discriminate);
    unfold first,c;rewrite untouched by discriminate;now apply Keys. }
  destruct (probe_ports n w xs third eq_refl Keep Clean) as [LP Answer].
  unfold final,cs,compress;fold c sc d;cbn [history run];fold first;rewrite history_app,run_app;fold second;cbn [history run];fold third;
    split;[constructor;auto;apply Forall_app;split;auto;constructor;auto|exact Answer].
Qed.
Lemma table_size w text:forall h,length (block_table w text h)=length text.
Proof. induction h;cbn [block_table];rewrite compressed_length;[apply length_map|unfold pair_keys;now rewrite tabulate_length]. Qed.
Definition pair_cmd n r:=Command n 3 3 0 (pair_code n (2^r)).
Definition extend n w k:=compress n w++[concatenate (k*n) n 4 0 3 0 4].
Fixpoint levels n w h:=match h with 0=>extend n w 0|S r=>
 levels n w r++pair_cmd n r::extend n (pair_bits n) (S r) end.
Lemma preserves_compress n w m i :run (compress n w) m 4 i=m 4 i.
Proof. unfold compress;cbn [run];rewrite run_app;cbn [run];rewrite !untouched by discriminate;
  rewrite prefix_retained by (apply sort_preserves;discriminate);now rewrite untouched by discriminate. Qed.
Lemma appended n w k xs m:n=length xs->RadixMachine.agrees n (m 0) (array xs)->
 let cs:=extend n w k in let st:=run cs m in
 Forall legal_stage (history cs m) /\(forall i,st 3 i=array (compressed w xs) i) /\
 (forall i,i<k*n->st 4 i=m 4 i) /\(forall i,i<n->st 4 (k*n+i)=array (compressed w xs) i).
Proof.
  intros -> K cs st;set (n:=length xs);set (first:=run (compress n w) m).
  destruct (compress_run w xs m K) as [L A];fold n first in L,A.
  set (c:=concatenate (k*n) n 4 0 3 0 4).
  destruct (concatenate_effect (k*n) n 4 0 3 0 4 first) as [C [Old [New _]]];fold c in C,Old,New;unfold region in Old,New;cbn [Nat.add] in Old,New.
  unfold st,cs,extend;fold n c;rewrite history_app,run_app;fold first;cbn [history run];split;[now apply Forall_app;auto using Forall_cons,Forall_nil|].
  split;[intros i;rewrite untouched by discriminate;apply A|];split;intros i I.
  - rewrite Old by exact I;apply preserves_compress.
  - rewrite New by exact I;apply A.
Qed.
Theorem level_port w text h m :let n:=length text in RadixMachine.agrees n (m 0) (array (map token_word text))->
 let cs:=levels n w h in let st:=run cs m in
 Forall legal_stage (history cs m) /\(forall i,st 3 i=array (block_table w text h) i) /\
 forall j i,j<=h->i<n->st 4 (j*n+i)=level_bank w text (j*n+i).
Proof.
  intro n;induction h as [|r IH];intros Start cs st.
  - destruct (appended n w 0 (map token_word text) m ltac:(now rewrite length_map) Start) as [L [D [_ B]]].
    split;[exact L|];split;[exact D|];intros j i J I;replace j with 0 by lia;rewrite stored_name by assumption;apply B;assumption.
  - destruct (IH Start) as [L [D W]];set (first:=run (levels n w r) m);fold first in D,W.
    set (c:=pair_cmd n r);set (next:=transition c first).
    set (prev:=block_table w text r);assert (Len:length prev=n) by (apply table_size).
    destruct (implements c first (pair_stage prev (2^r)) (pair_legal _ _) ltac:(cbn;lia)) as [LC Pair].
    { intros i I;unfold c,pair_cmd,write_at;cbn [inputs local lane_program pair_stage incoming right_port left_port];rewrite Len.
      cbn [execute pair_code padded_read plusE eval ltE banks calculate incoming left_port right_port];rewrite !D;reflexivity. }
    destruct (appended n (pair_bits n) (S r) (pair_keys prev (2^r)) next
      ltac:(unfold pair_keys;now rewrite tabulate_length,Len) Pair) as [J [Last [Past Now]]].
    unfold st,cs;cbn [levels];rewrite run_app,history_app;fold first c;cbn [run history];fold next.
    split;[apply Forall_app;split;auto|];split;[apply Last|];intros j i B I;rewrite stored_name by assumption.
    destruct (Nat.eq_dec j (S r)) as [->|K];[now apply Now|]. rewrite Past by nia;unfold next;rewrite untouched by discriminate.
    rewrite <-stored_name by assumption;apply W;lia.
Qed.

Lemma compress_time n w:time (compress n w)<=w*(40+16*scan_depth n)+35*scan_depth n+30.
Proof.
  unfold compress;cbn [time];rewrite (proj2 (append_charge _ _));pose proof (pass_time n 1 2 w);pose proof (search_budget (scan_depth n)).
  cbn [time copy probe_cmd lane_program budget expression_bound search_program];lia.
Qed.
Lemma extend_time n w k:time (extend n w k)<=group_depth n w+60.
Proof.
  unfold extend;rewrite (proj2 (append_charge _ _));pose proof (compress_time n w);unfold group_depth;cbn [time concatenate read_word plusE minusE ltE lane_program budget expression_bound];lia.
Qed.
Lemma levels_time n w h:time (levels n w h)<=group_depth n w+60+h*(group_depth n (pair_bits n)+100).
Proof.
  induction h;[cbn [levels Nat.mul];rewrite Nat.add_0_r;apply extend_time|];cbn [levels];rewrite (proj2 (append_charge _ _));cbn [time];
  pose proof (extend_time n (pair_bits n) (S h));cbn [pair_cmd lane_program pair_code budget expression_bound padded_read ltE plusE];nia.
Qed.
Lemma extend_width n w k cap:(k+1)*n<=cap->Forall (fun c=>width c<=cap) (extend n w k).
Proof.
  intro P;unfold extend,compress;apply Forall_app;split;[constructor;[cbn;lia|apply Forall_app;split;[apply sorted_width;nia|cbn;repeat constructor;cbn;nia]]|repeat constructor;cbn;nia].
Qed.
Lemma levels_width n w h cap:(h+1)*n<=cap->Forall (fun c=>width c<=cap) (levels n w h).
Proof. intro N;induction h;[apply extend_width;lia|];cbn [levels];apply Forall_app;split;[apply IHh;nia|constructor;[cbn;nia|apply extend_width;lia]]. Qed.
Theorem names_cost n w c:w<=c*scan_depth (n+2)->
 let h:=Nat.log2 n in let l:=scan_depth (n+2) in let cs:=levels n w h in let rate:=(56*c+500)*l^3 in
 time cs<=rate /\ effort cs<=(h+1)*n*rate.
Proof.
  intros W h l cs rate;pose proof (preprocessing_bound n w c W) as Pre;fold h l in Pre.
  pose proof (levels_time n w h) as T;fold cs in T.
  assert (DL:h<=l) by (pose proof (scan_depth_mono n (n+2) ltac:(lia));unfold h,l,scan_depth in *;lia).
  assert (LP:0<l) by (unfold l,scan_depth;lia).
  assert (G:l<=l^3) by (cbn [Nat.pow];nia).
  assert (B:time cs<=rate).
  { unfold rate,table_depth in *;replace (56*c+500) with ((56*c+300)+200) by lia;rewrite Nat.mul_add_distr_r.
    replace (h*(group_depth n (pair_bits n)+100)) with (h*(40+group_depth n (pair_bits n))+h*60) in T by nia;lia. }
  split;[exact B|];eapply Nat.le_trans;[apply bounded_width,levels_width;reflexivity|now apply Nat.mul_le_mono_l].
Qed.
