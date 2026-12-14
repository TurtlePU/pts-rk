From Stdlib Require Import Arith.PeanoNat Lists.List Bool Lia.
From PTSrk.ExplicitPTS Require Import ClosedTarget CompactViews CompactMachine CompactScope
  CompactRecords ParallelJudgments Framing RAMInput RAMLayout RAMFileLayout RecordCodec
  NetBits NetVector NetAdd Serial RAMFrameLanes.
From PTSrk.ExplicitPTS.research Require Import RadixPartition SparseViewNames
  RadixWork RadixCatalog RadixOperands RadixFile RadixSerial RadixCatalogCost.
Import ListNotations.
Set Implicit Arguments.

(** Repeated exports of the identity on the universe give a family of
    valid files with fixed maximum statement size. The last entry uses
    the first export twice, so it actually requests a catalog comparison. *)
Definition U := rank 0.
Definition J := ClosedTarget.node prod_tag U U.
Definition identity := lambda_code (sort_code 0) U (occurrence (index 0)).
Fixpoint copies k := match k with 0=>empty_lib | S k=>next_entry (copies k) identity J end.
Definition family k := next_entry (copies (S k)) (use_code 0 (use_code 0 (sort_code 0))) U.
Definition family_rows k := emit 0 (library_node (family k)) [].
Definition family_words k := RecordCodec.encode (family_rows k).

Lemma copies_scope k : scoped_file (copies k)=true.
Proof. induction k;[reflexivity|]. cbn [copies scoped_file];rewrite IHk;reflexivity. Qed.
Lemma copies_entries k : CompactScope.entries(copies k)=k.
Proof. induction k;cbn [copies CompactScope.entries];congruence. Qed.
Lemma family_scope k : scoped_file (family k)=true.
Proof. cbn [family scoped_file];rewrite copies_scope,copies_entries;reflexivity. Qed.

Lemma copies_state k : let s:=out(verify(copies k)) in
  count s=k /\ accepted s=true /\ (0<k -> statements s 0=J).
Proof.
  induction k as [|k IH];[cbn;repeat split;intros;lia|].
  destruct IH as [N [Ok J0]];cbn [copies verify sequence pure out count accepted statements].
  rewrite N,Ok. split;[reflexivity|]. split;[reflexivity|].
  intro;unfold store;destruct k;[reflexivity|]. apply J0;lia.
Qed.
Lemma family_verdict k : CompactScope.check (family k)=true.
Proof.
  unfold CompactScope.check;rewrite scope_pass_exact,family_scope;cbn [snd andb].
  destruct (copies_state (S k)) as [N [OK J0]].
  cbn [family verify sequence pure out count accepted statements].
  rewrite OK;cbn [andb]. unfold execute;fold execute.
  rewrite (J0 ltac:(lia));reflexivity.
Qed.
Lemma family_accept k : RadixFile.check_words (family_words k)=true.
Proof.
  unfold family_words,RadixFile.check_words,RadixFile.from_words;destruct (record_roundtrip (family_rows k)) as [A R];rewrite A,R.
  assert (Origin: CompactRecords.represents (family_rows k) (family k)) by (apply file_offsets;reflexivity).
  destruct Origin as [Frame Tags];apply framing_exact in Frame;rewrite Frame;cbn [andb].
  unfold parse;rewrite Tags,(read_library _ (family_scope k));cbn [fold_right option_map].
  now rewrite check_file_agrees,family_verdict.
Qed.

Lemma copies_nodes k : CompactRecords.nodes(library_node(copies k))=8*k+1.
Proof. induction k;[reflexivity|]. cbn [copies library_node CompactRecords.nodes]; rewrite IHk;cbn [identity J U proof_node raw_node CompactRecords.nodes];lia. Qed.
Lemma family_length k : length(family_words k)=32*S k+24.
Proof. unfold family_words,family_rows;rewrite words_count,emitted_size.
  cbn [family library_node CompactRecords.nodes];rewrite copies_nodes;cbn [proof_node raw_node U CompactRecords.nodes length];lia. Qed.
Lemma copies_size k : operands_size(file_operands(copies k))=2*k.
Proof. induction k;[reflexivity|]. cbn [copies file_operands];rewrite !operand_app,IHk.
  change (2+(0+2*k)=2*S k);lia. Qed.
Lemma operand_count k : operands_size(file_operands(family k))=2*S k.
Proof. change (operands_size(file_operands(copies(S k)))=2*S k);apply copies_size. Qed.

Lemma opcode_bound t : opcode t<58.
Proof. destruct t;vm_compute;lia. Qed.
Lemma emit_bound x cap : 58<=cap -> syntax_fits 0 x -> forall p tail, p+CompactRecords.nodes x<cap ->
  Forall (fun n=>n<cap) (RecordCodec.encode tail) ->
  Forall (fun n=>n<cap) (RecordCodec.encode (emit p x tail)).
Proof.
  intros C;induction x;intros Fit p tail Pos T;
    cbn [syntax_fits Nat.pow] in Fit;cbn [CompactRecords.nodes] in Pos;
    repeat match goal with H:_ /\ _ |- _=>destruct H end;
    cbn [emit RecordCodec.encode flat_map pack code limit app];
    try (pose proof (opcode_bound t));
    do 4 (constructor; [cbn [CompactRecords.nodes];lia|]);
    repeat first [assumption | apply IHx1 | apply IHx2 | apply IHx3 | apply IHx4 | apply IHx | lia].
Qed.

Lemma family_payload k : syntax_fits 0 (library_node (family k)).
Proof.
  assert (H:forall j,syntax_fits 0 (library_node(copies j))).
  { induction j;[exact (Nat.lt_0_succ _)|]. cbn [copies library_node syntax_fits];
    repeat split;try exact IHj;apply Nat.lt_0_succ. }
  cbn [family library_node syntax_fits];repeat split;try apply H;apply Nat.lt_0_succ.
Qed.

Definition stream_for b k := let ws:=family_words k in
  concat(map (NetVector.digits (width b (length ws))) ws).
Lemma family_stream b k : 0<b ->
  length(stream_for b k)=Serial.bits b (length(family_words k)) /\
  RadixSerial.decide false b (stream_for b k)=true.
Proof.
  intro B;set (ws:=family_words k);set (w:=width b (length ws)).
  assert (C:length ws+2<=2^w).
  { pose proof (NetBits.ex_bound (length ws)) as [_ L]. eapply Nat.le_trans;[exact L|].
    unfold w,width;apply Nat.pow_le_mono_r;nia. }
  assert (X:Forall (fun n=>n<2^w) ws).
  { unfold ws,family_words,family_rows. apply emit_bound;[unfold ws in C;rewrite family_length in C;lia|apply family_payload| |constructor].
    unfold ws,family_words,family_rows in C;rewrite words_count,emitted_size in C;cbn [length] in C;lia. }
  set (bs:=map (NetVector.digits w) ws).
  assert (L:length bs=length ws) by apply length_map.
  assert (W:Forall (fun x:list bool=>length x=width b (length bs)) bs).
  { rewrite L;unfold bs;apply Forall_map,Forall_forall;intros;apply digits_length. }
  change (length(concat bs)=Serial.bits b (length ws) /\ RadixSerial.decide false b (concat bs)=true).
  split;[rewrite (length_uniform _ _ W),L;reflexivity|].
  rewrite (@complete_word_stream false b bs B W);unfold bs;rewrite map_map.
  assert (V: map (fun n=>number(digits w n)) ws=ws).
  { transitivity (map (fun n:nat=>n) ws);[|apply map_id].
    apply map_ext_in;intros n H;apply digits_number;now apply (proj1 (Forall_forall _ _) X). }
  rewrite V;apply family_accept.
Qed.

Theorem accepted_family_work (b k:nat) (A:Set) (wire:A) : 0<b ->
 let ws:=family_words k in let ts:=file_operands(family k) in
 let n:=length(stream_for b k) in let f:=field_bits b (length ws) in
 length ws=32*S k+24 /\ RadixSerial.decide false b (stream_for b k)=true /\
 exists d w, batch_paths wire (2*f) (narrow_banks f ts) d w /\
 n*Nat.log2_up(n+2) <= b*(b+3)*28*7*w.
Proof.
  intros Pos ws ts n f;destruct (@family_stream b k Pos) as [Bits Valid].
  split;[apply family_length|split;[exact Valid|]]. unfold n;rewrite Bits.
  set (r:=S k). pose proof (family_length k) as Q;fold r ws in Q.
  pose proof (operand_count k) as Mass;fold r ts in Mass.
  set (js:=RadixCatalog.exponent ts).
  assert (J: S(operands_size ts)<=2^js) by (unfold js,RadixCatalog.exponent;apply Nat.log2_up_le_pow2;lia).
  assert (L:0<js).
  { destruct js;[cbn [Nat.pow] in J;unfold r in *;lia|lia]. }
  assert (Log:NetBits.exponent(length ws)<=7*js).
  { unfold NetBits.exponent; eapply Nat.le_trans with (m:=5+js);[|lia].
    apply Nat.log2_up_le_pow2;[lia|]. rewrite Nat.pow_add_r;cbn [Nat.pow];unfold r in *;lia. }
  destruct (@padded_batch_log_lower A wire (length ws) b (2*f) (2*r) (narrow_banks f ts) 28 7 1)
    as [d [w [Run Bound]]];try (unfold r in *;lia).
  - unfold narrow_banks;rewrite length_map,length_seq;exact Log.
  - unfold f, field_bits;nia.
  - apply Forall_forall;intros tree Inp;unfold narrow_banks in Inp;apply in_map_iff in Inp as [j [<- _]].
    rewrite bank_count;unfold local_rows,actual_pairs;rewrite length_map,numbered_length,length_map.
    unfold local_sites,sites;rewrite length_app,length_map,length_seq.
    unfold catalog_bank,catalog_text;rewrite length_map,length_app,flat_prefix_length;lia.
  - exists d,w;split;[exact Run|];rewrite Nat.mul_1_r in Bound;exact Bound.
Qed.

Print Assumptions family_stream.
Print Assumptions accepted_family_work.
