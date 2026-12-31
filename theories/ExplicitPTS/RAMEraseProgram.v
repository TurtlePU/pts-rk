From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RecordRequests RAMFrameLanes RAMScopeFields RecordCodec RAMEraseWords
  RAMErasePacking RAMEraseStorage RAMEraseRegion RAMEraseScan RAMEraseGather RAMEraseColumns RAMErasePointers
  PRAMScan PRAMProgram PRAMState PRAMRows PRAMNames GroupMachine GroupedRanges RadixMachine RangeMachine RankBlocks.
Import ListNotations.

(** The owner bank is defined on the physical input. Padding lanes use
    their own address as a separate sort key and emit no cells. *)
Definition padding xs p dst:=Command (capacity xs) p p dst
  (Publish Lane (Select (ltE Lane (Const (length xs))) (ReadAt LeftBank Lane) Lane)).
Lemma padding_effect xs p dst m:RadixMachine.agrees (length xs) (m p) (owner xs)->
  let c:=padding xs p dst in RadixMachine.agrees (capacity xs) (transition c m dst) (group xs) /\legal_stage (as_stage c m) /\
  stage_work (as_stage c m)<=10*capacity xs /\stage_span (as_stage c m)<=10.
Proof.
  intros P c;destruct (command_lane c m ltac:(intros;reflexivity)) as [L D].
  split;[|split;[exact L|]].
  - intros i I;change (transition c m (destination c) i=group xs i);rewrite (D i I);
    cbn [c padding lane_program incoming execute snd eval calculate ltE left_port banks];unfold group;
      destruct (Nat.ltb_spec0 i (length xs));cbn [Nat.eqb Nat.b2n];auto.
  - rewrite Nat.mul_comm;apply uniform_blocks;cbn [c padding lane_program budget expression_bound ltE];lia.
Qed.
Definition lanes_out xs:=S (2*capacity xs).
Definition field_port f base:=match f with tokens=>base|depths=>S base|RAMEraseColumns.sizes=>S (S base) end.
Definition field_src f:=match f with tokens=>1|depths=>3|RAMEraseColumns.sizes=>18 end.
Definition capacity_of xs k:=match k with
  |5|6|7|8=>capacity xs
  |19|20|27|28|29=>lanes_out xs
  |21|22|23=>2*length xs |24|25|26=>2*capacity xs |_=>length xs end.
Definition contents xs k:=match k with
  |0=>tags xs |1=>field_input tokens xs |2=>ends xs |3=>current_h xs |4=>owner xs
  |5=>group xs |6=>keys (rounds xs) (group xs) |7=>origin xs |8=>scanned xs
  |9=>boundary_key xs false|10=>boundary_key xs true
  |11=>first_slot xs|12=>last_slot xs
  |13=>safe_slot xs false|14=>safe_slot xs true
  |15=>position xs|16=>fun i=>starts xs (safe_slot xs true i)
  |17=>difference xs|18=>extent xs|19=>dense_slot xs|20=>address xs
  |21=>record_pairs tokens xs|22=>record_pairs depths xs|23=>record_pairs RAMEraseColumns.sizes xs
  |24=>sorted_pairs tokens xs|25=>sorted_pairs depths xs|26=>sorted_pairs RAMEraseColumns.sizes xs
  |27=>dense_field tokens xs|28=>dense_field depths xs|29=>dense_field RAMEraseColumns.sizes xs|_=>fun _=>0 end.
Definition ready xs m k:=RadixMachine.agrees (capacity_of xs k) (m k) (contents xs k).
Definition prepared xs m k:=forall p,p<k->ready xs m p.
Definition recipe xs k:=let n:=length xs in let cap:=capacity xs in let h:=rounds xs in let q:=lanes_out xs in
  match k with
  |5=>[padding xs 4 5]
  |6=>construct h 5 6 30
  |7=>[original_cmd h 6 7]
  |8=>width_cmd xs 7 0 8::scan_commands cap 8 (scan_depth cap)
  |9=>[boundary_command xs 5 2 9 false]|10=>[boundary_command xs 5 2 10 true]
  |11=>[bounds n cap (S h) 9 6 11]|12=>[bounds n cap (S h) 10 6 12]
  |13=>[safe_cmd xs 0 11 13]|14=>[safe_cmd xs 0 12 14]
  |15=>[acc_cmd xs 13 8 15]|16=>[acc_cmd xs 14 8 16]
  |17=>[diff_cmd xs 15 16 17]|18=>[extent_cmd xs 0 17 18]
  |19=>[gather_slot xs q 8 19]|20=>[addr_cmd xs q 19 8 20]
  |21=>[record_cmd xs tokens 0 1 21]|22=>[record_cmd xs depths 0 3 22]|23=>[record_cmd xs RAMEraseColumns.sizes 0 18 23]
  |24=>[reorder xs tokens 7 21 24]|25=>[reorder xs depths 7 22 25]|26=>[reorder xs RAMEraseColumns.sizes 7 23 26]
  |27=>[select_cmd xs q 20 24 27 0]|28=>[select_cmd xs q 20 25 28 0]|29=>[select_cmd xs q 20 26 29 1]
  |_=>[] end.
Definition build xs:=flat_map (recipe xs) (seq 5 25).
Definition stage_price xs:=200*(rounds xs+2)*(scan_depth (capacity xs)+2).
Definition paid xs cs m:=Forall legal_stage (history cs m) /\ work (history cs m)<=lanes_out xs*stage_price xs /\
  span (history cs m)<=stage_price xs.
Lemma single_price xs c m w t:legal_stage (as_stage c m)->stage_work (as_stage c m)<=w->
  stage_span (as_stage c m)<=t->w<=lanes_out xs*stage_price xs->t<=stage_price xs->paid xs [c] m.
Proof. intros L W T B K;split;[constructor;[exact L|constructor]|];cbn [history];rewrite work_cons,span_cons;
  change (work []) with 0;change (span []) with 0;lia. Qed.
Lemma cap_large xs :length xs<=capacity xs.
Proof. apply covers. Qed.
Lemma price_bound xs :
  let n:=length xs in let cap:=capacity xs in let h:=rounds xs in let g:=scan_depth cap in let p:=stage_price xs in
  2*n<=lanes_out xs /\cap<=lanes_out xs /\n<=cap /\120<=p /\50*(h+2)<=p /\12+h<=p /\
  10+(h+h)*(40+16*g)<=p /\40+16*g<=p.
Proof. intros n cap h g p;pose proof (cap_large xs);fold n cap in H;unfold p,stage_price,lanes_out;fold h cap g;repeat split;nia. Qed.
Local Ltac source R j :=
  let H:=fresh in pose proof (R j ltac:(lia)) as H;
  cbn [ready capacity_of contents] in H;
  first [exact H|match goal with xs:list record |- _ =>let K:=fresh in pose proof (cap_large xs) as K;
     intros i I;apply H;lia end].
Local Ltac stage_end H :=
  let E:=fresh in let L:=fresh in let W:=fresh in let T:=fresh in
  first [destruct H as [E [L [W T]]];split;[exact E|eapply single_price;[exact L|exact W|exact T| |]]
        |destruct H as [L [E [W T]]];split;[exact E|eapply single_price;[exact L|exact W|exact T| |]]];
  match goal with xs:list record |- _ =>
    let B:=fresh in pose proof (price_bound xs) as B;cbv zeta in B;repeat destruct B as [? B];
    try change (2^rounds xs) with (capacity xs);
    try change (S (2*capacity xs)) with (lanes_out xs);
    nia end.

Lemma next_bank xs k m:5<=k<30 ->prepared xs m k ->
  ready xs (run (recipe xs k) m) k /\ paid xs (recipe xs k) m.
Proof.
  intros K R;assert (I:In k (seq 5 25)) by (apply in_seq;lia).
  cbn in I;repeat (destruct I as [I|I];[subst k;clear K;shelve|]);contradiction.
  Unshelve.
  - pose proof (padding_effect xs 4 5 m ltac:(source R 4)) as H;stage_end H.
  - destruct (physical_orders xs m 5 6 30 ltac:(source R 5) ltac:(discriminate)) as [E [L [W T]]].
    split;[exact E|];change (paid xs (construct (rounds xs) 5 6 30) m);split;[exact L|].
    destruct (price_bound xs) as [_ [Cap [_ [_ [_ [_ [Price _]]]]]]];split.
    + etransitivity;[exact W|apply Nat.mul_le_mono;assumption].
    + eapply Nat.le_trans;[exact T|exact Price].
  - pose proof (originals (rounds xs) (group xs) 6 7 m ltac:(source R 6)) as H;stage_end H.
  - set (c:=width_cmd xs 7 0 8);set (m0:=transition c m);set (cap:=capacity xs);set (cs:=scan_commands cap 8 (scan_depth cap)).
    destruct (widths_effect xs 7 0 8 m ltac:(source R 7) ltac:(source R 0)) as [L [V [W T]]];fold c m0 in L,V,W,T.
    destruct (offset_scan xs 8 m0 V) as [E [L' [W' T']]];fold cap cs in E,L',W',T'.
    split;[exact E|];change (paid xs (c::cs) m);unfold paid;cbn [history];fold m0;split;[now constructor|].
    rewrite work_cons,span_cons;pose proof (price_bound xs) as B;cbv zeta in B;repeat destruct B as [? B];fold cap in W,W',T,T',B;split;nia.
  - assert (G:RadixMachine.agrees (length xs) (m 5) (group xs)) by (intros i I;apply (R 5 ltac:(lia));change (i<capacity xs);pose proof (cap_large xs);lia).
    pose proof (boundary_formed xs 5 2 9 false m G ltac:(source R 2)) as H;stage_end H.
  - assert (G:RadixMachine.agrees (length xs) (m 5) (group xs)) by (intros i I;apply (R 5 ltac:(lia));change (i<capacity xs);pose proof (cap_large xs);lia).
    pose proof (boundary_formed xs 5 2 10 true m G ltac:(source R 2)) as H;stage_end H.
  - pose proof (boundary_found xs false 9 6 11 m ltac:(source R 9) ltac:(source R 6)) as H;stage_end H.
  - pose proof (boundary_found xs true 10 6 12 m ltac:(source R 10) ltac:(source R 6)) as H;stage_end H.
  - pose proof (safe_effect xs false 0 11 13 m ltac:(source R 0) ltac:(source R 11)) as H;stage_end H.
  - pose proof (safe_effect xs true 0 12 14 m ltac:(source R 0) ltac:(source R 12)) as H;stage_end H.
  - pose proof (safe_acc xs false 13 8 15 m ltac:(source R 13) ltac:(source R 8)) as H;stage_end H.
  - pose proof (safe_acc xs true 14 8 16 m ltac:(source R 14) ltac:(source R 8)) as H;stage_end H.
  - pose proof (diff_effect xs 15 16 17 m ltac:(source R 15) ltac:(source R 16)) as H;stage_end H.
  - pose proof (extent_effect xs 0 17 18 m ltac:(source R 0) ltac:(source R 17)) as H;stage_end H.
  - pose proof (gather_slots xs (lanes_out xs) 8 19 m ltac:(source R 8)) as H;stage_end H.
  - pose proof (addr_effect xs (lanes_out xs) 19 8 20 m ltac:(source R 19) ltac:(source R 8)) as H;stage_end H.
  - pose proof (record_effect xs tokens 0 1 21 m ltac:(source R 0) ltac:(source R 1)) as H;stage_end H.
  - pose proof (record_effect xs depths 0 3 22 m ltac:(source R 0) ltac:(source R 3)) as H;stage_end H.
  - pose proof (record_effect xs RAMEraseColumns.sizes 0 18 23 m ltac:(source R 0) ltac:(source R 18)) as H;stage_end H.
  - pose proof (reorder_effect xs tokens 7 21 24 m ltac:(source R 7) ltac:(source R 21)) as H;stage_end H.
  - pose proof (reorder_effect xs depths 7 22 25 m ltac:(source R 7) ltac:(source R 22)) as H;stage_end H.
  - pose proof (reorder_effect xs RAMEraseColumns.sizes 7 23 26 m ltac:(source R 7) ltac:(source R 23)) as H;stage_end H.
  - pose proof (dense_field_effect xs tokens (lanes_out xs) 20 24 27 m ltac:(source R 20) ltac:(source R 24)) as H;stage_end H.
  - pose proof (dense_field_effect xs depths (lanes_out xs) 20 25 28 m ltac:(source R 20) ltac:(source R 25)) as H;stage_end H.
  - pose proof (dense_field_effect xs RAMEraseColumns.sizes (lanes_out xs) 20 26 29 m ltac:(source R 20) ltac:(source R 26)) as H;stage_end H.
Qed.

Definition writes_from k cs := Forall (fun c=>k<=destination c) cs.
Lemma scan_writes k n p r:k<=p ->writes_from k (scan_commands n p r).
Proof. intro P;induction r;[constructor|cbn [scan_commands];apply Forall_app;split;[exact IHr|repeat constructor;exact P]]. Qed.
Lemma sort_writes k n p q r:k<=p->k<=q ->writes_from k (sorting n p q r).
Proof.
  intros P Q;induction r;[constructor|];cbn [sorting];apply Forall_app;split;[exact IHr|].
  unfold partition_pass;constructor;[exact Q|];apply Forall_app;split;[now apply scan_writes|repeat constructor;exact P].
Qed.
Lemma recipe_writes xs k:5<=k<30 ->writes_from k (recipe xs k).
Proof.
  intros K;assert (I:In k (seq 5 25)) by (apply in_seq;lia).
  cbn in I;repeat (destruct I as [I|I];[subst k;clear K;shelve|]);contradiction.
  Unshelve.
  all: try solve [repeat constructor].
  - constructor;[reflexivity|apply sort_writes;lia].
  - constructor;[reflexivity|apply scan_writes;lia].
Qed.
Lemma advance xs k m:5<=k<30 ->prepared xs m k->prepared xs (run (recipe xs k) m) (S k) /\ paid xs (recipe xs k) m.
Proof.
  intros K P;destruct (next_bank xs k m K P) as [R B];split;[|assumption].
  intros p I;destruct (Nat.eq_dec p k) as [->|N];[assumption|];intros j J.
  rewrite prefix_retained;[apply P;lia|].
  pose proof (recipe_writes xs k K) as F;eapply Forall_impl;[|exact F];cbn;lia.
Qed.
Lemma successive xs n:forall k m,5<=k ->k+n<=30 ->prepared xs m k ->
 let cs:=flat_map (recipe xs) (seq k n) in let t:=history cs m in
 prepared xs (run cs m) (k+n) /\Forall legal_stage t /\work t<=n*(lanes_out xs*stage_price xs) /\span t<=n*stage_price xs.
Proof.
  induction n;intros k m A B P cs t.
  - rewrite Nat.add_0_r;split;[exact P|];split;[constructor|split;reflexivity].
  - destruct (advance xs k m ltac:(lia) P) as [P' [L [W T]]];
    destruct (IHn (S k) (run (recipe xs k) m) ltac:(lia) ltac:(lia) P') as [Q [L' [W' T']]].
    unfold t,cs;cbn [seq flat_map];rewrite run_app,history_app;replace (k+S n) with (S k+n) by lia.
    split;[exact Q|];split;[apply Forall_app;auto|];rewrite work_app,span_app;cbn [Nat.mul];split;lia.
Qed.
Theorem erased_banks xs m:prepared xs m 5 ->
 let cs:=build xs in let t:=history cs m in
 prepared xs (run cs m) 30 /\Forall legal_stage t /\work t<=25*(lanes_out xs*stage_price xs) /\span t<=25*stage_price xs.
Proof. exact (successive xs 25 5 m ltac:(lia) ltac:(lia)). Qed.
Lemma output_field xs m f:prepared xs m 30 ->
 RadixMachine.agrees (lanes_out xs) (m (field_port f 27)) (dense_field f xs).
Proof. intro M;destruct f;[apply (M 27)|apply (M 28)|apply (M 29)];lia. Qed.
