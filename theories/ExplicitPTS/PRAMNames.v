From Stdlib Require Import Arith.PeanoNat List Bool Lia Sorting.Sorted Sorting.Permutation.
From PTSrk.ExplicitPTS Require Import PRAMScan PRAMRadix Intervals PairSchedule BlockNames.
Import ListNotations.

(** Each input lane probes one shared, sorted bank. Equal words run the
    identical deterministic search and thus receive the same address.
    Repeated keys are allowed. *)
Fixpoint probe (fuel : nat) (xs : list nat) key lo hi :=
  match fuel with
  | 0 => lo
  | S r =>
    let m := lo + (hi-lo)/2 in
    match Nat.compare (nth m xs 0) key with
    | Eq => m
    | Lt => probe r xs key (S m) hi
    | Gt => probe r xs key lo m
    end
  end.

Lemma sorted_addresses xs : ordered (fun x => x) xs ->
  forall i j, i <= j -> j < length xs -> nth i xs 0 <= nth j xs 0.
Proof.
  intros O; induction O as [|x xs O IH F]; intros [|i] [|j] L G;
    simpl in *; try lia; auto with arith.
  apply (proj1 (Forall_forall _ _) F); apply nth_In; lia.
Qed.

Lemma halves k d : d <= 2^(S k) ->
  d/2 <= 2^k /\ d - S (d/2) <= 2^k.
Proof.
  rewrite Nat.pow_succ_r'; intros D.
  pose proof (Nat.div_mod d 2 ltac:(lia)); pose proof (Nat.mod_upper_bound d 2 ltac:(lia)); lia.
Qed.

Lemma probe_hits fuel xs key lo hi k :
  ordered (fun x => x) xs ->
  lo <= k < hi -> hi <= length xs -> nth k xs 0 = key ->
  hi-lo <= 2^fuel ->
  nth_error xs (probe fuel xs key lo hi) = Some key.
Proof.
  intros O; revert lo hi; induction fuel as [|r IH]; intros lo hi K H V W.
  - cbn [Nat.pow] in W; replace lo with k by lia; simpl.
    rewrite nth_error_nth' with (d:=0) by lia; congruence.
  - cbn [probe]; set (m := lo+(hi-lo)/2).
    pose proof (halves _ _ W) as [L R].
    assert (M : lo <= m < hi).
    { unfold m; pose proof (Nat.div_lt (hi-lo) 2 ltac:(lia) ltac:(lia)); lia. }
    destruct (nth m xs 0 ?= key) eqn:E.
    + apply Nat.compare_eq_iff in E; rewrite nth_error_nth' with (d:=0) by lia; congruence.
    + apply Nat.compare_lt_iff in E.
      assert (m < k).
      { destruct (Nat.le_gt_cases k m); [|lia].
        pose proof (sorted_addresses xs O k m H0 ltac:(lia)); lia. }
      apply IH; unfold m in *; lia.
    + apply Nat.compare_gt_iff in E.
      assert (k < m).
      { destruct (Nat.le_gt_cases m k); [|lia].
        pose proof (sorted_addresses xs O m k H0 ltac:(lia)); lia. }
      apply IH; unfold m in *; lia.
Qed.

Definition compressed (w : nat) (keys : list nat) :=
  let sorted := radix w keys in
  map (fun key => probe (scan_depth (length keys)) sorted key 0 (length keys)) keys.

Lemma compressed_length w keys : length (compressed w keys) = length keys.
Proof. unfold compressed; apply length_map. Qed.

Lemma name_hits w keys key : Forall (fun x => x < 2^w) keys -> In key keys ->
  nth_error (radix w keys)
    (probe (scan_depth (length keys)) (radix w keys) key 0 (length keys)) = Some key.
Proof.
  intros B I; pose proof (radix_permutation w keys) as P.
  pose proof (Permutation_length P) as L; apply (Permutation_in _ P) in I.
  apply In_nth_error in I as [k E].
  assert (K : k < length (radix w keys)) by (apply nth_error_Some; congruence).
  eapply probe_hits with (k:=k); try lia.
  - apply radix_sorted; assumption.
  - eapply nth_error_nth; exact E.
  - rewrite Nat.sub_0_r; apply covers.
Qed.

Lemma read_map {A} (f : A -> nat) xs (d : A) i : i < length xs ->
  nth i (map f xs) 0 = f (nth i xs d).
Proof. intros L; rewrite (nth_indep _ _ (f d)) by (rewrite length_map; lia); apply map_nth. Qed.

Theorem compressed_exact w keys : Forall (fun x => x < 2^w) keys ->
  forall i j, i < length keys -> j < length keys ->
  (nth i (compressed w keys) 0 = nth j (compressed w keys) 0 <->
   nth i keys 0 = nth j keys 0).
Proof.
  intros B i j I J; unfold compressed; rewrite !(read_map _ _ 0) by assumption.
  split; [intro E|intros ->; reflexivity].
  pose proof (name_hits w keys _ B (nth_In keys 0 I)).
  pose proof (name_hits w keys _ B (nth_In keys 0 J)); congruence.
Qed.

Theorem compressed_bounded w keys i : Forall (fun x => x < 2^w) keys ->
  i < length keys -> nth i (compressed w keys) 0 < length keys.
Proof.
  intros B I; unfold compressed; rewrite (read_map _ _ 0) by assumption.
  pose proof (name_hits w keys _ B (nth_In keys 0 I)) as H.
  pose proof (Permutation_length (radix_permutation w keys)) as L.
  assert (K : probe (scan_depth (length keys)) (radix w keys) (nth i keys 0) 0
    (length keys) < length (radix w keys)) by (apply nth_error_Some; rewrite H; discriminate).
  lia.
Qed.

Definition token_word t :=
  match t with
  | rank_token r => 4*r
  | global_token k => 4*k+1
  | index_token k => 4*k+2
  | binary_token op => 4*(match op with
    | ClosedTarget.prod_tag => 0 | ClosedTarget.lam_tag => 1 | ClosedTarget.app_tag => 2 end)+3
  end.

Lemma token_word_inj x y : token_word x = token_word y -> x = y.
Proof.
  destruct x as [r|k|k|o], y as [s|j|j|p]; cbn [token_word];
    try destruct o; try destruct p; intros; f_equal; lia.
Qed.

Definition padded (names : list nat) i :=
  if i <? length names then S (nth i names 0) else 0.

Definition tabulate n (f : nat -> nat) := map f (seq 0 n).
Lemma tabulate_length n f : length (tabulate n f) = n.
Proof. unfold tabulate; now rewrite length_map, length_seq. Qed.

Lemma tabulate_read n f i : i < n -> nth i (tabulate n f) 0 = f i.
Proof.
  intros I; apply nth_error_nth.
  unfold tabulate; rewrite nth_error_map, nth_error_seq.
  now rewrite (proj2 (Nat.ltb_lt _ _) I).
Qed.

Definition pair_key n a b := a*(S n) + b.
Lemma pair_key_inj n a b c d : b <= n -> d <= n ->
  pair_key n a b = pair_key n c d -> a=c /\ b=d.
Proof. unfold pair_key; intros B D E; destruct (Nat.lt_trichotomy a c) as [L|[->|L]]; nia. Qed.

Definition pair_keys names width :=
  let n := length names in
  tabulate n (fun i => pair_key n (padded names i) (padded names (i+width))).

Definition pair_bits n := 2*scan_depth (S n).
Lemma pair_key_bits n a b : a <= n -> b <= n ->
  pair_key n a b < 2^(pair_bits n).
Proof.
  intros; pose proof (covers (S n)) as C; unfold pair_bits, pair_key.
  rewrite (Nat.mul_comm 2 (scan_depth (S n))), Nat.pow_mul_r.
  set (q := 2^scan_depth (S n)) in *; change (a*(S n)+b < q*(q*1)); nia.
Qed.

Definition valid_names n (names : list nat) :=
  length names = n /\ (forall i, i<n -> nth i names 0 < n).

Lemma padded_bound n names i : valid_names n names -> padded names i <= n.
Proof.
  intros [L R]; unfold padded; rewrite L; destruct (Nat.ltb_spec i n); [specialize (R i); lia|lia].
Qed.

Lemma pair_words_fit n names width : valid_names n names ->
  Forall (fun k => k < 2^(pair_bits n)) (pair_keys names width).
Proof.
  intros V; unfold pair_keys, tabulate; destruct V as [L B]; rewrite L.
  apply Forall_forall; intros k E; apply in_map_iff in E as (i & <- & I).
  apply pair_key_bits; apply padded_bound; split; auto.
Qed.

Fixpoint block_table (w : nat) (text : list token) (level : nat) : list nat :=
  match level with
  | 0 => compressed w (map token_word text)
  | S h =>
    let previous := block_table w text h in
    compressed (pair_bits (length text)) (pair_keys previous (2^h))
  end.

Definition fits w text := Forall (fun k => k < 2^w) (map token_word text).

Lemma valid_block_table w text h : fits w text ->
  valid_names (length text) (block_table w text h).
Proof.
  intro F; induction h as [|h IH]; cbn [block_table].
  - split; [now rewrite compressed_length, length_map|].
    intros i I; rewrite <- (length_map token_word text); apply compressed_bounded; auto.
    rewrite length_map; auto.
  - destruct IH as [L B].
    assert (K : length (pair_keys (block_table w text h) (2^h)) = length text)
      by (unfold pair_keys; rewrite tabulate_length; exact L).
    split; [now rewrite compressed_length|]; intros i I.
    pose proof (pair_words_fit _ _ (2^h) (conj L B)) as D.
    pose proof (compressed_bounded _ _ i D ltac:(lia)); lia.
Qed.

Lemma slice_half {A} (text : list A) i d :
  skipn d (slice text i (d+d)) = slice text (i+d) d.
Proof.
  unfold slice; rewrite skipn_firstn_comm, skipn_skipn.
  replace (d+d-d) with d by lia; replace (d+i) with (i+d) by lia; reflexivity.
Qed.

Lemma slice_empty {A} (text : list A) i d : 0 < d ->
  (slice text i d = [] <-> length text <= i).
Proof.
  intro P; split.
  - intro E; apply (f_equal (@length _)) in E; unfold slice in E.
    rewrite length_firstn, length_skipn in E; simpl in E; lia.
  - intro I; apply length_zero_iff_nil; unfold slice; rewrite length_firstn, length_skipn; lia.
Qed.

Lemma slice_one {A} (text : list A) (d : A) i : i < length text ->
  slice text i 1 = [nth i text d].
Proof. unfold slice; revert i; induction text; intros [|i] H; cbn in *; try lia; auto with arith. Qed.

Lemma padded_equivalence {A} (text : list A) names width :
  length names = length text -> 0 < width ->
  (forall i j, i < length text -> j < length text ->
    (nth i names 0 = nth j names 0 <-> slice text i width = slice text j width)) ->
  forall i j, padded names i = padded names j <-> slice text i width = slice text j width.
Proof.
  intros L W E i j; unfold padded; rewrite L.
  destruct (Nat.ltb_spec i (length text)) as [I|I],
           (Nat.ltb_spec j (length text)) as [J|J].
  - rewrite <- (E i j I J); intuition congruence.
  - rewrite (proj2 (slice_empty text j width W) J); rewrite slice_empty by lia; lia.
  - rewrite (proj2 (slice_empty text i width W) I).
    split; [discriminate|intro H; symmetry in H; apply slice_empty in H; lia].
  - rewrite (proj2 (slice_empty text i width W) I), (proj2 (slice_empty text j width W) J); tauto.
Qed.

Theorem block_table_exact w text h : fits w text -> forall i j,
  padded (block_table w text h) i = padded (block_table w text h) j <->
  slice text i (2^h) = slice text j (2^h).
Proof.
  intros F; induction h as [|h IH]; apply padded_equivalence;
    try apply (proj1 (valid_block_table _ _ _ F));
    try (apply Nat.neq_0_lt_0; apply Nat.pow_nonzero; lia).
  - intros i j I J; cbn [block_table]; rewrite compressed_exact by (rewrite ?length_map; assumption).
    rewrite !(read_map _ _ (rank_token 0)) by assumption.
    rewrite !slice_one with (d:=rank_token 0) by assumption; split; intro E; [apply token_word_inj in E|]; congruence.
  - intros i j I J; cbn [block_table]; set (names := block_table w text h).
    pose proof (valid_block_table _ _ h F) as V; fold names in V.
    pose proof (proj1 V) as L.
    rewrite compressed_exact by (first [apply pair_words_fit; exact V
       | unfold pair_keys; rewrite tabulate_length; lia]).
    unfold pair_keys; rewrite !tabulate_read by lia.
    rewrite Nat.pow_succ_r'; replace (2*2^h) with (2^h+2^h) by lia.
    split.
    + intro E; apply pair_key_inj in E as [A B];
        try (rewrite L; apply padded_bound; exact V).
      unfold names in A,B; apply IH in A; apply IH in B; rewrite !slice_split; congruence.
    + intro E.
      assert (A : slice text i (2^h) = slice text j (2^h)).
      { rewrite (short_prefix text i (2^h) (2^h+2^h) ltac:(lia)),
                (short_prefix text j (2^h) (2^h+2^h) ltac:(lia)); congruence. }
      apply (f_equal (skipn (2^h))) in E; rewrite !slice_half in E.
      apply IH in A; apply IH in E; fold names in A,E; now rewrite A,E.
Qed.

Definition range_query w text i j len :=
  let h := Nat.log2 len in
  let slack := len - 2^h in
  let names := block_table w text h in
  (padded names i =? padded names j) &&
  (padded names (i+slack) =? padded names (j+slack)).

Theorem range_query_correct w text i j len :
  fits w text -> 0 < len -> i+len <= length text -> j+len <= length text ->
  (range_query w text i j len = true <-> slice text i len = slice text j len).
Proof.
  intros F P I J; rewrite <- (two_blocks_exact text i j len P I J).
  unfold range_query, two_blocks; rewrite andb_true_iff, !Nat.eqb_eq, !block_table_exact by exact F.
  pose proof (Nat.log2_spec len ltac:(lia)) as K.
  pose proof (Nat.pow_nonzero 2 (Nat.log2 len) ltac:(lia)) as N.
  rewrite !block_names_exact by lia; reflexivity.
Qed.
