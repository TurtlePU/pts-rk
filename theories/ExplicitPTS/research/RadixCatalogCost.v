From Stdlib Require Import Arith.PeanoNat Lists.List Lia.
From PTSrk.ExplicitPTS Require Import NetBits NetAdd NetVector Serial CompactRecords Framing
  CompactMachine ClosedTarget RAMInput RecordCodec RecordRequests PRAMInputBounds PRAMNames Intervals RAMPreparedFile.
From PTSrk.ExplicitPTS.research Require Import AdaptiveMarker.
From PTSrk.ExplicitPTS.research Require Import RadixPartition RadixInteraction RadixGroups
  RadixOccurrenceGroups RadixWork SparseViewNames RadixCatalog RadixOperands.
Import ListNotations.
Set Implicit Arguments.

Definition local_sites ts j := sites (catalog_bank ts) (padded_atlas ts) (2^j).
Definition old_names ts j := build (catalog_bank ts) 0 (padded_atlas ts) radix_pair_rank j.
Definition half_pair ts j := successors (catalog_bank ts) (padded_atlas ts) (2^j) (old_names ts j).
Definition actual_pairs ts j := map (half_pair ts j) (local_sites ts (S j)).
Definition numbered {A} (xs:list A) := combine (seq 0 (length xs)) xs.
Lemma numbered_length {A} (xs:list A) : length (numbered xs)=length xs.
Proof. unfold numbered;rewrite length_combine,length_seq;lia. Qed.

(** Each sort carries the home row as its payload. The archive is indexed
    by level and row within that level. Its payload is the actual saved name. *)
Definition local_rows field ts j := map (fun p:nat*(nat*nat) =>
  (pair_word field (snd p), pair_word field (snd p) ++ digits field (fst p))) (numbered (actual_pairs ts j)).
Definition archive_rows field ts j := map (fun p:nat*(site*nat) =>
  (pair_word field (j,fst p),pair_word field (j,fst p) ++ digits field (snd (snd p)))) (numbered (old_names ts j)).

Lemma old_names_count ts j : length (old_names ts j)=length(local_sites ts j).
Proof. destruct j;unfold old_names,local_sites;cbn [build Nat.pow];now rewrite length_map. Qed.

Lemma local_row_count field ts j : length(local_rows field ts j) <= 2+7*operands_size ts.
Proof. unfold local_rows,actual_pairs;rewrite length_map,numbered_length,length_map;apply atlas_level_budget. Qed.
Lemma archive_row_count field ts j : length(archive_rows field ts j) <= 2+7*operands_size ts.
Proof. unfold archive_rows;rewrite length_map,numbered_length,old_names_count;apply atlas_level_budget. Qed.

Definition as_bank (xs:list(cursor RadixPorts.bytes)) :=
  pack_rows (Nat.log2_up (S(length xs))) xs.
Lemma bank_count xs : opt_leaves(as_bank xs)=length xs.
Proof.
  unfold as_bank;rewrite <-opt_length,pack_rows_contents;[reflexivity|].
  assert (S(length xs)<=2^Nat.log2_up(S(length xs))) by (apply Nat.log2_up_le_pow2;lia);lia.
Qed.
Definition narrow_banks field ts :=
  map (fun j=>as_bank (local_rows field ts j)) (seq 0 (RadixCatalog.exponent ts)).
Definition archived field ts :=
  flat_map (archive_rows field ts) (seq 0 (S (RadixCatalog.exponent ts))).

Lemma archive_total field ts : length(archived field ts) <=
    S (RadixCatalog.exponent ts)*(2+7*operands_size ts).
Proof.
  unfold archived; eapply Nat.le_trans;[apply flat_length_bound with
    (bound:=fun _ =>2+7*operands_size ts);intros;apply archive_row_count|].
  assert (Fold: forall (js:list nat) n,
    fold_right Nat.add 0 (map (fun _=>n) js) = length js*n).
  { induction js;intros;cbn [length Nat.mul map fold_right];[reflexivity|now rewrite IHjs]. }
  rewrite Fold,length_seq;lia.
Qed.

Definition field_bits multiplier q := (multiplier+4)*NetBits.exponent q.

Theorem catalog_sort_work ts q multiplier (A:Set) (wire:A) :
  operands_size ts<=q -> 0<multiplier ->
  let field:=field_bits multiplier q in
  exists d w e v,
    batch_paths wire (2*field) (narrow_banks field ts) d w /\
    batch_paths wire (2*field) [as_bank (archived field ts)] e v /\
    w+v <= 2*work_factor 7 14 (2*(multiplier+4)) 1 1 *
        (Serial.bits multiplier q+1) * Nat.log2_up (Serial.bits multiplier q+2).
Proof.
  intros Rows M field.
  set (levels:= NetBits.exponent q).
  assert (Spos:0<levels) by apply NetBits.exponent_pos.
  assert (Levels:RadixCatalog.exponent ts<=levels) by
    (unfold RadixCatalog.exponent,levels,NetBits.exponent;apply Nat.log2_up_le_mono;lia).
  eapply physical_batch_serial_work with (narrow:=7*(q+1)) (wide:=14*(q+1)*levels).
  - exact M.
  - lia.
  - nia.
  - unfold field,field_bits;fold levels;nia.
  - lia.
  - lia.
  - unfold field,field_bits;lia.
  - unfold narrow_banks;rewrite length_map,length_seq;lia.
  - cbn;lia.
  - apply Forall_forall;intros inp I;unfold narrow_banks in I.
    apply in_map_iff in I as [j [<- _]];rewrite bank_count;eapply Nat.le_trans;[apply local_row_count|lia].
  - constructor;[|constructor]. rewrite bank_count;pose proof (archive_total field ts) as Bound.
    eapply Nat.le_trans;[exact Bound|].
    assert (Count:S(RadixCatalog.exponent ts)<=2*levels) by lia.
    eapply Nat.le_trans with (m:=(2*levels)*(7*(q+1))).
    + apply Nat.mul_le_mono;lia.
    + nia.
Qed.
Theorem parsed_catalog_sort_work (xs:list Framing.record) f multiplier
    (A:Set) (wire:A) : CompactRecords.parse xs=Some f -> 0<multiplier ->
  let q:=length xs in let ts:=file_operands f in let field:=field_bits multiplier q in
  exists d w e v,
    batch_paths wire (2*field) (narrow_banks field ts) d w /\
    batch_paths wire (2*field) [as_bank (archived field ts)] e v /\
    w+v <= 2*work_factor 7 14 (2*(multiplier+4)) 1 1 *
        (Serial.bits multiplier q+1) * Nat.log2_up (Serial.bits multiplier q+2).
Proof.
  intros P M q ts field;apply catalog_sort_work;[|assumption].
  pose proof (file_operand_budget f);pose proof (parse_storage _ _ P);unfold ts,q;lia.
Qed.
Print Assumptions parsed_catalog_sort_work.

Definition tag_fits bits (t:option tag) := match t with Some a=>argument a<2^bits | None=>True end.
Fixpoint syntax_fits bits (x:RAMInput.node) :=
  match x with
  | leaf a => argument a<2^bits
  | unary a u => argument a<2^bits /\ syntax_fits bits u
  | binary a u v => argument a<2^bits /\ syntax_fits bits u /\ syntax_fits bits v
  | ternary a u v z => argument a<2^bits /\ syntax_fits bits u /\ syntax_fits bits v /\ syntax_fits bits z
  | quaternary a u v z t => argument a<2^bits /\ syntax_fits bits u /\ syntax_fits bits v /\ syntax_fits bits z /\ syntax_fits bits t
  end.
Lemma spelled_fits bits x : forall tail,
  Forall (tag_fits bits) (spell x tail) <-> syntax_fits bits x /\ Forall (tag_fits bits) tail.
Proof.
  induction x;intro tail;cbn [spell syntax_fits];rewrite Forall_cons_iff;
    cbn [tag_fits];rewrite ?IHx,?IHx1,?IHx2,?IHx3,?IHx4;tauto.
Qed.
Lemma parsed_fits xs f bits : parse xs=Some f -> inputs_fit bits xs ->
  syntax_fits bits (library_node f).
Proof.
  intros P Fit;apply (proj1 (spelled_fits bits (library_node f) []));rewrite <- (parse_spells _ _ P).
  apply Forall_forall;intros [t|] I;[|exact Logic.I].
  apply In_nth_error in I as [i E];rewrite nth_error_map in E.
  unfold inputs_fit,tag_at in Fit. destruct (nth_error xs i) as [r|] eqn:R;try discriminate.
  cbn in E;injection E as E. apply (Fit i);rewrite R;exact E.
Qed.

Definition tokens_fit bits t :=
  Forall (fun a=>token_word a<2^(4+bits)) (Intervals.prefix t).
Lemma raw_transformed bits t : syntax_fits bits (raw_node t) ->
  tokens_fit bits (embed t) /\ forall k, tokens_fit bits (mark k t).
Proof.
  induction t as [r|s|i|o l L r R];intro B.
  all:assert (P:0<2^bits) by (pose proof (Nat.pow_nonzero 2 bits ltac:(lia));lia).
  1-3: cbn [raw_node syntax_fits argument] in B;split;try intro k;unfold tokens_fit;
    cbn [mark embed marker Intervals.prefix];try destruct (i ?= k);
    cbn [marker Intervals.prefix];apply Forall_cons.
  all:try apply Forall_nil.
  all:try solve [cbn [token_word];rewrite Nat.pow_add_r;change (2^4) with 16;lia].
  destruct o;cbn [raw_node syntax_fits] in B;destruct B as [_ [U V]];
    destruct (L U) as [LE LM];destruct (R V) as [RE RM];split;try intro d;
    unfold tokens_fit in *;cbn [mark embed Intervals.prefix];apply Forall_cons.
  all:try solve [cbn [token_word];rewrite Nat.pow_add_r;change (2^4) with 16;lia].
  all:apply Forall_app;split;auto.
Qed.

Lemma inline_labels bits c : syntax_fits bits (proof_node c) ->
  Forall (tokens_fit bits) (inline_operands c).
Proof.
  induction c;intro Fit;cbn [inline_operands];try apply Forall_nil;
    cbn [proof_node syntax_fits] in Fit;repeat match type of Fit with _ /\ _ => destruct Fit as [? Fit] end.
  all:try solve [apply Forall_app;split;auto].
  - constructor;[|apply Forall_app;split;auto].
    apply (proj2 (@raw_transformed bits B ltac:(assumption))).
  - auto.
Qed.

Lemma declared_labels bits t : syntax_fits bits (raw_node t) ->
  Forall (tokens_fit bits) (declared_operands t).
Proof.
  destruct t as [r|s|i|[| |] l r];intro B;cbn [declared_operands];try apply Forall_nil.
  cbn [raw_node syntax_fits] in B;destruct B as [_ [L R]].
  constructor;[apply (proj1 (@raw_transformed _ _ L))|].
  constructor;[apply (proj2 (@raw_transformed _ _ R))|constructor].
Qed.
Lemma file_labels bits f : syntax_fits bits (library_node f) -> Forall (tokens_fit bits) (file_operands f).
Proof.
  induction f;intro B;cbn [file_operands];[constructor|].
  cbn [library_node syntax_fits] in B;destruct B as [_ [P [C T]]].
  rewrite !Forall_app;repeat split;auto using inline_labels,declared_labels.
Qed.

Theorem catalog_labels_fit xs f bits : parse xs=Some f -> inputs_fit bits xs ->
  Forall (fun a=>a<2^(4+bits)) (catalog_bank (file_operands f)).
Proof.
  intros P W;unfold catalog_bank,catalog_text;rewrite Forall_map,Forall_app;split.
  - pose proof (@file_labels bits f (parsed_fits P W)) as F;induction F;[constructor|].
    cbn [flat_map];apply Forall_app;split;auto.
  - cbn [Intervals.prefix marker];constructor;[|constructor].
    pose proof (Nat.pow_nonzero 2 bits ltac:(lia));rewrite Nat.pow_add_r;cbn [token_word Nat.pow];lia.
Qed.

Lemma nth_below bound xs default : default<bound -> Forall (fun x=>x<bound) xs ->
  forall i, nth i xs default<bound.
Proof. intros D F;induction F;intros [|i];cbn;auto. Qed.

Lemma site_token_below data vs cap : 0<cap -> Forall (fun x=>x<cap) data ->
  forall w s k, token data 0 vs w s k <cap.
Proof.
  intros P F w [p|id block] k.
  - apply nth_below;assumption.
  - assert (H:forall view z p,token_at data 0 view z p<cap).
    { induction view as [|[src len] tl IH];intros z p;cbn [token_at];[exact P|].
      destruct (p <? z+len);[apply nth_below;assumption|apply IH]. }
    apply H.
Qed.
Lemma read_named_below cap rows : 0<cap -> Forall (fun p:site*nat=>snd p<cap) rows ->
  forall s, read_name rows s<cap.
Proof.
  intros P F;induction F as [|[a n] ts N F IH];intro s;[exact P|].
  cbn [read_name];destruct (site_equal s a);auto.
Qed.

Lemma level_names_below ts cap j : 2+7*operands_size ts <= cap ->
  Forall (fun x=>x<cap) (catalog_bank ts) ->
  Forall (fun p:site*nat=>snd p<cap) (old_names ts j).
Proof.
  intros Size Base;unfold old_names;destruct j as [|j];cbn [build];rewrite Forall_map;
   apply Forall_forall;intros s Present;cbn [snd].
  - apply site_token_below;[lia|exact Base].
  - eapply Nat.lt_le_trans;[apply radix_pair_rank_bound,in_map;exact Present|].
    rewrite length_map. eapply Nat.le_trans;[exact (@atlas_level_budget ts (S j))|exact Size].
Qed.

Definition fits_pair cap (p:nat*nat) := fst p<cap /\ snd p<cap.
Lemma actual_keys_below ts cap j : 2+7*operands_size ts<=cap ->
  Forall (fun x=>x<cap) (catalog_bank ts) -> Forall (fits_pair cap) (actual_pairs ts j).
Proof.
  intros Size Base;unfold actual_pairs;rewrite Forall_map;apply Forall_forall;intros s _.
  unfold fits_pair,half_pair,successors;cbn [fst snd];unfold SparseViewNames.read;
    split;apply read_named_below;[lia|apply level_names_below;assumption|lia|apply level_names_below;assumption].
Qed.

Lemma field_capacity multiplier q : 0<multiplier -> 2+7*q <= 2^field_bits multiplier q.
Proof.
  intros M;set (levels:= NetBits.exponent q).
  pose proof (NetBits.ex_bound q) as [_ B];fold levels in B.
  assert (L:0<levels) by apply NetBits.exponent_pos.
  assert (7*2^levels<=2^(3+levels)) by (rewrite Nat.pow_add_r;cbn [Nat.pow];lia).
  eapply Nat.le_trans with (m:=2^(3+levels));[lia|].
  unfold field_bits;fold levels;apply Nat.pow_le_mono_r;nia.
Qed.

(** The aligned input has four words per encoded record. Its serial word
    count [length ws] sets both the physical key width and the bit budget.
    Every component of every successor key fits that width losslessly. *)
Theorem serial_catalog_sort_work ws f multiplier (A:Set) (wire:A) : 
  RecordCodec.aligned ws=true -> parse (RecordCodec.records ws)=Some f -> 0<multiplier ->
  let q:=length ws in let ts:=file_operands f in let field:=field_bits multiplier q in
  Forall (fun x => x<2^(multiplier*NetBits.exponent q)) ws ->
  (forall j,Forall (fits_pair (2^field)) (actual_pairs ts j)) /\
  exists d w e v,
    batch_paths wire (2*field) (narrow_banks field ts) d w /\
    batch_paths wire (2*field) [as_bank (archived field ts)] e v /\
    w+v <= 2*work_factor 7 14 (2*(multiplier+4)) 1 1 *
        (Serial.bits multiplier q+1) * Nat.log2_up (Serial.bits multiplier q+2).
Proof.
  intros Aligned P M q ts field Fit.
  pose proof (file_operand_budget f) as B;pose proof (parse_storage _ _ P) as Size.
  unfold RecordCodec.records in Size;rewrite length_map,length_seq in Size.
  assert (Rows:operands_size ts<=q).
  { unfold ts,q. assert (length ws / 4 <= length ws) by (apply Nat.div_le_upper_bound;lia);lia. }
  split;[|now apply catalog_sort_work].
  intro j;apply actual_keys_below.
  - pose proof (field_capacity q M) as C;unfold field;lia.
  - pose proof (catalog_labels_fit P (payloads_fit ws _ Fit)) as V;unfold ts.
    eapply Forall_impl;[|exact V]. intros x H;eapply Nat.lt_le_trans;[exact H|].
    unfold field,field_bits;apply Nat.pow_le_mono_r;pose proof (NetBits.exponent_pos q);nia.
Qed.
Print Assumptions catalog_labels_fit.
Print Assumptions serial_catalog_sort_work.
