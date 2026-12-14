From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import ClosedTarget Intervals Streaming PRAMScan PRAMRadix
  PRAMNames PRAMProgram PRAMTables PRAMClosed PRAMPattern PRAMRows.
Import ListNotations.

(** Each output lane uses binary search for its body token in the array
    of prefix widths. In a copy of the argument it adjusts indices by
    the body's local binder depth. No closedness of the argument is
    required. *)
Fixpoint owner (fuel : nat) (starts : bank) j lo hi :=
  match fuel with 0 => lo | S f =>
    let m:=lo+(hi-lo)/2 in
    if starts m <=? j then owner f starts j m hi else owner f starts j lo m
  end.

Lemma owner_spec fuel starts j k lo hi :
  lo<=k<hi -> hi-lo<=2^fuel ->
  (forall m, lo<=m<hi -> (starts m<=j <-> m<=k)) ->
  owner fuel starts j lo hi=k.
Proof.
  revert lo hi; induction fuel; intros lo hi K W F.
  - cbn [owner]; cbn [Nat.pow] in W; lia.
  - cbn [owner]; set (m:=lo+(hi-lo)/2).
    assert (M : lo<=m<hi) by (unfold m; pose proof (Nat.div_lt (hi-lo) 2 ltac:(lia) ltac:(lia)); lia).
    rewrite Nat.pow_succ_r' in W; pose proof (Nat.div_mod (hi-lo) 2 ltac:(lia)).
    pose proof (Nat.mod_upper_bound (hi-lo) 2 ltac:(lia)).
    specialize (F m M) as T; destruct (Nat.leb_spec (starts m) j); apply IHfuel.
    all: try (unfold m in *; lia); intros; apply F; lia.
Qed.

Definition default_cell : cell := (rank_token 0,0).
Definition widths_by_size v (cells : list cell) i :=
  match instruction (nth i cells default_cell) with inl _ => 1 | inr _ => v end.
Definition starts v cells i := before (scan (widths_by_size v cells) (scan_depth (length cells))) i.

Lemma starts_prefix v cells i : i<=length cells ->
  starts v cells i=PRAMScan.prefix (widths_by_size v cells) i.
Proof. unfold starts; apply scan_exclusive. Qed.

Lemma starts_tail v b bs i : i<=length bs ->
  starts v (b::bs) (S i) = widths_by_size v (b::bs) 0 + starts v bs i.
Proof.
  intro I; rewrite !starts_prefix by (simpl; lia); rewrite prefix_shift; reflexivity.
Qed.

Lemma expansion_width arg cells i :
  length (expansion arg (nth i cells default_cell)) = widths_by_size (length arg) cells i.
Proof.
  unfold expansion, widths_by_size; destruct (instruction _); [reflexivity|apply length_map].
Qed.

Lemma total_extent arg cells : starts (length arg) cells (length cells) = length (flat_map (expansion arg) cells).
Proof.
  induction cells as [|c cs IH]; [reflexivity|].
  cbn [length]; rewrite starts_tail by lia; rewrite IH, <- expansion_width.
  cbn [nth flat_map]; now rewrite length_app.
Qed.

Lemma located_chunk arg cells : forall j, j<length (flat_map (expansion arg) cells) ->
  exists k, k<length cells /\
   starts (length arg) cells k<=j<starts (length arg) cells (S k) /\
   nth j (flat_map (expansion arg) cells) (rank_token 0) =
   nth (j-starts (length arg) cells k) (expansion arg (nth k cells default_cell)) (rank_token 0).
Proof.
  induction cells as [|c cells IH]; intros j J; [simpl in J; lia|].
  cbn [flat_map] in *; rewrite length_app in J.
  set (d:=length (expansion arg c)).
  assert (W : widths_by_size (length arg) (c::cells) 0=d) by (exact (eq_sym (expansion_width arg (c::cells) 0))).
  destruct (Nat.lt_ge_cases j d) as [L|R].
  - exists 0; split; [simpl; lia|]; rewrite starts_tail by lia; rewrite W.
    change (0<=j<d+0 /\ nth j (expansion arg c++flat_map (expansion arg) cells) (rank_token 0)=
      nth (j-0) (expansion arg c) (rank_token 0)); rewrite app_nth1 by assumption; rewrite Nat.sub_0_r; auto with arith.
  - specialize (IH (j-d) ltac:(unfold d in *; lia)) as (k&K&Bounds&E).
    exists (S k); split; [simpl; lia|]; rewrite !starts_tail by lia; rewrite W.
    rewrite app_nth2 by assumption; fold d; rewrite E; cbn [nth].
    replace (j-(d+starts (length arg) cells k)) with (j-d-starts (length arg) cells k) by lia; intuition lia.
Qed.

Lemma starts_monotone v cells i j : i<=j -> j<=length cells -> starts v cells i<=starts v cells j.
Proof. intros; rewrite !starts_prefix by lia; now apply prefix_mono. Qed.

Definition find_body v cells j := owner (scan_depth (length cells)) (starts v cells) j 0 (length cells).

Lemma owner_in_chunk arg cells j :
  j<length (flat_map (expansion arg) cells) ->
  let k := find_body (length arg) cells j in
  k<length cells /\ starts (length arg) cells k<=j<starts (length arg) cells (S k) /\
  nth j (flat_map (expansion arg) cells) (rank_token 0) =
  nth (j-starts (length arg) cells k) (expansion arg (nth k cells default_cell)) (rank_token 0).
Proof.
  intro J; destruct (located_chunk arg cells j J) as (k & K & Bounds & E).
  assert (P : find_body (length arg) cells j = k).
  { unfold find_body; apply owner_spec; [lia|rewrite Nat.sub_0_r; apply covers|].
    intros m M; destruct (Nat.le_gt_cases m k).
    - pose proof (starts_monotone (length arg) cells m k ltac:(lia) ltac:(lia)); lia.
    - pose proof (starts_monotone (length arg) cells (S k) m ltac:(lia) ltac:(lia)); lia. }
  cbv zeta; rewrite P; tauto.
Qed.

Definition generated arg cells j :=
  let v:=length arg in let k:=find_body v cells j in
  match instruction (nth k cells default_cell) with inl t=>t | inr h =>
    lifted h (nth (j-starts v cells k) arg default_cell) end.

Lemma generated_correct arg cells j : j<length (flat_map (expansion arg) cells) ->
  generated arg cells j=nth j (flat_map (expansion arg) cells) (rank_token 0).
Proof.
  intro J; destruct (owner_in_chunk _ _ _ J) as [K [B E]]; rewrite E; unfold generated.
  set (i:=find_body (length arg) cells j) in *.
  rewrite !starts_prefix in B by lia; change (PRAMScan.prefix (widths_by_size (length arg) cells) i<=j<
      PRAMScan.prefix (widths_by_size (length arg) cells) i+widths_by_size (length arg) cells i) in B.
  unfold widths_by_size at 3 in B.
  unfold expansion; destruct (instruction (nth i cells default_cell)) as [t|h].
  - rewrite starts_prefix by lia; replace (j-PRAMScan.prefix (widths_by_size (length arg) cells) i) with 0 by lia; reflexivity.
  - rewrite starts_prefix by lia.
    rewrite (nth_indep _ _ (lifted h default_cell)) by (rewrite length_map; lia).
    now rewrite map_nth.
Qed.

Definition generated_eq arg body (target : list token) :=
  let n:=length target in let nb:=length body in
  (nb<=?n) && (starts (length arg) body nb =? n) &&
  forallb (fun j => token_word (generated arg body j)=? token_word (nth j target (rank_token 0))) (seq 0 n).

Lemma expanded_at_least arg cells : 0<length arg -> length cells<=length (flat_map (expansion arg) cells).
Proof.
  intros P; induction cells; [reflexivity|]; cbn [flat_map length]; rewrite length_app.
  assert (Q : 0<length (expansion arg a)) by
    (unfold expansion; destruct (instruction a); rewrite ?length_map; simpl; lia).
  lia.
Qed.

Theorem generated_eq_spec arg body target : 0<length arg ->
  (generated_eq arg body target=true <-> flat_map (expansion arg) body=target).
Proof.
  intros P; unfold generated_eq; rewrite !andb_true_iff, Nat.leb_le, Nat.eqb_eq, all_bits, total_extent.
  split.
  - intros [[_ L] H]; apply nth_ext with (d:=rank_token 0) (d':=rank_token 0); auto.
    intros n N; specialize (H n ltac:(lia)); apply Nat.eqb_eq, token_word_inj in H; now rewrite generated_correct in H.
  - intros <-; split; [split; [now apply expanded_at_least|reflexivity]|].
    intros j J; now rewrite generated_correct, Nat.eqb_refl by assumption.
Qed.

Corollary inline_open b v T :
  generated_eq (annotate 0 v) (annotate 0 b) (Intervals.prefix T)=true <-> substitute 0 v b=T.
Proof.
  rewrite generated_eq_spec, substitution_stream.
  - split; [apply prefix_inj|intros ->; reflexivity].
  - destruct v; simpl; lia.
Qed.
