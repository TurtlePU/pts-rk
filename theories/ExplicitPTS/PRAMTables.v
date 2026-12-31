From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import ClosedTarget Intervals PRAMScan PRAMNames PRAMProgram.
Import ListNotations.

Definition tag_word (t : token) :=
  match t with rank_token _ => 0 | global_token _ => 1 | index_token _ => 2 | binary_token _ => 3 end.
Definition payload_word (t : token) :=
  match t with rank_token r | global_token r | index_token r => r
  | binary_token o => match o with prod_tag => 0 | lam_tag => 1 | app_tag => 2 end end.

Lemma fields_encode t : 4*payload_word t + tag_word t = token_word t.
Proof. destruct t; simpl; lia. Qed.

Definition encode_code :=
  Publish Lane (plusE (Calc Times (Const 4) (ReadAt RightBank Lane)) (ReadAt LeftBank Lane)).
Definition encode_stage text := Stage (length text)
  (banks (array (map tag_word text)) (array (map payload_word text))) encode_code
  (array (map token_word text)).

Lemma encode_legal text : legal_stage (encode_stage text).
Proof.
  split; [intros i I; split; auto|intros; exact H1].
  change (nth i (map token_word text) 0 =
          4*nth i (map payload_word text) 0+nth i (map tag_word text) 0).
  rewrite !(read_map _ _ (rank_token 0)) by assumption; symmetry; apply fields_encode.
Qed.

Definition padded_read n index := Select (ltE index (Const n))
  (plusE (ReadAt LeftBank index) (Const 1)) (Const 0).
Definition pair_code n d := Publish Lane
  (plusE (Calc Times (padded_read n Lane) (Const (S n)))
         (padded_read n (plusE Lane (Const d)))).

Lemma padded_value names i rho e m : m LeftBank = array names ->
  eval m i rho (padded_read (length names) e) = padded names (eval m i rho e).
Proof.
  intro H; cbn [padded_read eval ltE plusE calculate].
  rewrite H; unfold padded, array; destruct (eval m i rho e <? length names); cbn [Nat.b2n Nat.eqb]; lia.
Qed.

Definition pair_stage names d := Stage (length names) (banks (array names) empty)
  (pair_code (length names) d) (array (pair_keys names d)).

Lemma pair_legal names d : legal_stage (pair_stage names d).
Proof.
  split; [intros i I; split; auto|intros; exact H1].
  cbn [pair_stage output write_at local inputs pair_code execute eval plusE calculate fst snd].
  rewrite !padded_value by reflexivity.
  unfold array, pair_keys; rewrite tabulate_read by assumption; reflexivity.
Qed.

(** The input banks of the first round contain the tag and payload words
    already in the text. A higher level reads the saved preceding level,
    forms both half names simultaneously, and compresses the pair keys.
    [table_stages] keeps every preceding level for later four-read queries. *)
Fixpoint table_stages w text h :=
  match h with
  | 0 => encode_stage text :: group_stages w (map token_word text)
  | S r =>
    let previous := block_table w text r in
    table_stages w text r ++
      (pair_stage previous (2^r) :: group_stages (pair_bits (length text)) (pair_keys previous (2^r)))
  end.

Definition table_depth n w h :=
  40 + group_depth n w + h*(40+group_depth n (pair_bits n)).

Theorem table_construction w text h : fits w text ->
  Forall legal_stage (table_stages w text h) /\
  work (table_stages w text h) <= length text * table_depth (length text) w h /\
  span (table_stages w text h) <= table_depth (length text) w h.
Proof.
  intro F; set (n := length text); induction h as [|r [LL [WW TT]]].
  - cbn [table_stages]; destruct (group_realized w (map token_word text)) as [L [W T]].
    rewrite length_map in W,T; fold n in W,T.
    split; [constructor; [apply encode_legal|exact L]|].
    change (stage_work (encode_stage text)+work (group_stages w (map token_word text)) <= n*table_depth n w 0 /\
      stage_span (encode_stage text)+span (group_stages w (map token_word text)) <= table_depth n w 0).
    pose proof (stage_work_bound (encode_stage text)) as P; pose proof (stage_span_bound (encode_stage text)) as Q.
    cbn [encode_stage encode_code local lanes budget expression_bound plusE Nat.add] in P,Q.
    fold n in P; unfold table_depth; nia.
  - cbn [table_stages]; set (names := block_table w text r).
    assert (L : length names = n) by (apply (proj1 (valid_block_table _ _ _ F))).
    assert (K : length (pair_keys names (2^r)) = n) by (unfold pair_keys; now rewrite tabulate_length).
    fold n; destruct (group_realized (pair_bits n) (pair_keys names (2^r))) as [GL [GW GT]].
    rewrite K in GW,GT; split.
    + apply Forall_app; split; auto; constructor; [apply pair_legal|assumption].
    + rewrite work_app, span_app.
      set (g := group_stages (pair_bits n) (pair_keys names (2^r))).
      change (work (table_stages w text r) + (stage_work (pair_stage names (2^r))+work g) <= n*table_depth n w (S r) /\
         span (table_stages w text r) + (stage_span (pair_stage names (2^r))+span g) <= table_depth n w (S r)).
      pose proof (stage_work_bound (pair_stage names (2^r))) as P.
      pose proof (stage_span_bound (pair_stage names (2^r))) as Q.
      cbn [pair_stage pair_code local lanes budget expression_bound plusE padded_read ltE
           Nat.max Nat.add] in P,Q; rewrite L in P.
      fold g in GW,GT; unfold table_depth in *; fold n in WW,TT; nia.
Qed.

Theorem all_name_levels w text :
  fits w text ->
  let n := length text in let h := Nat.log2 n in
  Forall legal_stage (table_stages w text h) /\
  work (table_stages w text h) <= n * table_depth n w h /\
  span (table_stages w text h) <= table_depth n w h /\
  (forall i j l, 0<l -> i+l <= n -> j+l <= n ->
    (range_query w text i j l = true <-> BlockNames.slice text i l = BlockNames.slice text j l)).
Proof.
  intros F n h; destruct (table_construction w text h F) as [L [W S]].
  repeat split; try assumption; intros; apply (range_query_correct _ _ _ _ _ F); assumption.
Qed.

Lemma level_produced w text h : forall k, k<=h ->
  exists s, In s (table_stages w text h) /\ output s = array (block_table w text k).
Proof.
  induction h as [|h IH]; intros k K.
  - replace k with 0 by lia.
    exists (search_stage w (map token_word text)); split; [|reflexivity].
    cbn [table_stages]; right; unfold group_stages; apply in_or_app; right; simpl; auto.
  - destruct (Nat.eq_dec k (S h)) as [->|N].
    + exists (search_stage (pair_bits (length text)) (pair_keys (block_table w text h) (2^h))).
      split; [|reflexivity]; cbn [table_stages]; apply in_or_app; right; right.
      unfold group_stages; apply in_or_app; right; simpl; auto.
    + destruct (IH k ltac:(lia)) as (s & I & E); exists s; split; auto.
      cbn [table_stages]; apply in_or_app; auto.
Qed.

Lemma scan_depth_mono n m : n<=m -> scan_depth n <= scan_depth m.
Proof. unfold scan_depth; auto with arith; intro L; apply le_n_S, Nat.log2_le_mono; exact L. Qed.

Theorem preprocessing_bound n w c :
  let l := scan_depth (n+2) in w <= c*l ->
  table_depth n w (Nat.log2 n) <= (56*c+300)*l^3.
Proof.
  intros l W; assert (N : scan_depth n <= l) by (apply scan_depth_mono; lia).
  assert (M : scan_depth (S n) <= l) by (apply scan_depth_mono; lia).
  assert (H : Nat.log2 n <= l) by (unfold scan_depth in N; lia).
  assert (P : 0<l) by (unfold l, scan_depth; lia).
  unfold table_depth, group_depth, pair_bits.
  set (d := scan_depth n) in *; set (e := scan_depth (S n)) in *.
  assert (D : 40+16*d <= 56*l) by lia.
  pose proof (Nat.mul_le_mono _ _ _ _ W D) as A.
  assert (K : 40+2*e*(40+16*d)+35*d+12 <= 199*l*l) by nia.
  pose proof (Nat.mul_le_mono _ _ _ _ H K) as B.
  assert (L3 : l*l <= l^3).
  { change (l*l <= l*(l*(l*1))); nia. }
  assert (L1 : l <= l^3) by (eapply Nat.le_trans; [|exact L3]; nia).
  pose proof (Nat.mul_le_mono_l _ _ (56*c) L3) as C.
  replace (c*l*(56*l)) with ((56*c)*(l*l)) in A by nia.
  replace (l*(199*l*l)) with (199*l^3) in B by (cbn [Nat.pow]; nia).
  rewrite (Nat.mul_add_distr_r (56*c) 300 (l^3)).
  replace (40+(2*e*(40+16*d)+35*d+12)) with
    (40+2*e*(40+16*d)+35*d+12) by lia.
  clear D M H L3 W K; lia.
Qed.

Theorem name_table_pram w c text :
  fits w text -> w <= c*scan_depth (length text+2) ->
  let n := length text in let l := scan_depth (n+2) in let h := Nat.log2 n in
  Forall legal_stage (table_stages w text h) /\
  work (table_stages w text h) <= n*((56*c+300)*l^3) /\
  span (table_stages w text h) <= (56*c+300)*l^3 /\
  (forall len i j, 0<len -> i+len<=n -> j+len<=n ->
    exists s, In s (table_stages w text h) /\
      (output s i = output s j /\
       output s (i+(len-2^Nat.log2 len)) = output s (j+(len-2^Nat.log2 len))
       <-> BlockNames.slice text i len = BlockNames.slice text j len)).
Proof.
  intros F B n l h; destruct (table_construction w text h F) as [L [W T]].
  pose proof (preprocessing_bound n w c B) as E; fold l h in E.
  split; [exact L|]; split; [eapply Nat.le_trans; [exact W|apply Nat.mul_le_mono_l; exact E]|].
  split; [exact (Nat.le_trans _ _ _ T E)|]; intros len i j P I J.
  assert (K : Nat.log2 len <= h) by (apply Nat.log2_le_mono; lia).
  destruct (level_produced w text h _ K) as (s & M & D); exists s; split; auto; rewrite D.
  rewrite <- (range_query_correct _ _ _ _ _ F P I J).
  unfold range_query, padded, array; rewrite (proj1 (valid_block_table _ _ _ F)).
  pose proof (Nat.log2_spec len ltac:(lia)) as G; pose proof (Nat.pow_nonzero 2 (Nat.log2 len) ltac:(lia)).
  fold n in I,J |- *.
  rewrite (proj2 (Nat.ltb_lt i n) ltac:(lia)), (proj2 (Nat.ltb_lt j n) ltac:(lia)),
    (proj2 (Nat.ltb_lt (i+(len-2^Nat.log2 len)) n) ltac:(lia)),
    (proj2 (Nat.ltb_lt (j+(len-2^Nat.log2 len)) n) ltac:(lia)).
  rewrite andb_true_iff, !Nat.eqb_eq; intuition congruence.
Qed.
