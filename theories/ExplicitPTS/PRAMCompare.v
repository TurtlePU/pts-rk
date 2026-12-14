From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import ClosedTarget Intervals PairSchedule BlockNames
  PRAMScan PRAMNames PRAMTables PRAMClosed.
Import ListNotations.

(** One row compares a pattern against an interval in a shared token
    bank. Each hole refers to the same candidate interval. Starts are
    obtained by a prefix scan of literal/candidate widths. *)
Definition width_bank v (ps : list (option token)) i :=
  width v (nth i ps None).

Lemma width_prefix v ps : PRAMScan.prefix (width_bank v ps) (length ps) =
  sum (map (width v) ps).
Proof.
  induction ps as [|p ps IH]; [reflexivity|].
  cbn [length]; rewrite PRAMRadix.prefix_shift.
  change (width v p + PRAMScan.prefix (width_bank v ps) (length ps) = _)
    || change (width v p + PRAMScan.prefix (width_bank v ps) (length ps) =
               width v p + sum (map (width v) ps)).
  rewrite IH; reflexivity.
Qed.

Definition offset v ps i := before (scan (width_bank v ps) (scan_depth (length ps))) i.

Lemma offset_spec v ps i : i<=length ps -> offset v ps i = PRAMScan.prefix (width_bank v ps) i.
Proof. unfold offset; apply scan_exclusive. Qed.

Lemma offset_tail v p ps i : i <= length ps ->
  offset v (p::ps) (S i) = width v p + offset v ps i.
Proof.
  intro I; rewrite !offset_spec by (simpl; lia); rewrite PRAMRadix.prefix_shift; reflexivity.
Qed.

Lemma offset_total V ps : offset (length V) ps (length ps) = length (flat_map (piece V) ps).
Proof. rewrite offset_spec by lia; rewrite width_prefix; apply total_width. Qed.

Lemma offset_split_bound v ps i : i<length ps ->
  offset v ps i + width v (nth i ps None) <= offset v ps (length ps).
Proof.
  intro I; rewrite !offset_spec by lia.
  apply (prefix_mono (width_bank v ps) (S i) (length ps)); lia.
Qed.

Lemma covered_pieces text V ps : forall start,
  start+length (flat_map (piece V) ps)<=length text ->
  ((forall i, i<length ps ->
      slice text (start+offset (length V) ps i) (width (length V) (nth i ps None)) =
      piece V (nth i ps None)) <->
   slice text start (length (flat_map (piece V) ps)) = flat_map (piece V) ps).
Proof.
  induction ps as [|p ps IH]; intros start B.
  - cbn [length flat_map slice firstn]; split; auto; intros H i I; lia.
  - cbn [flat_map] in *; rewrite length_app in *; rewrite slice_split.
    set (a := piece V p); set (b := flat_map (piece V) ps).
    rewrite <- (ranges_append text start a b) || idtac.
    assert (L : length (slice text start (length a))=length a).
    { unfold slice; rewrite length_firstn, length_skipn, Nat.min_l; unfold a,b in *; lia. }
    split.
    + intro H; assert (P := H 0 ltac:(simpl; lia)); cbn [nth offset before] in P.
      rewrite Nat.add_0_r in P; rewrite <- (piece_width V p) in P; fold a in P; rewrite P.
      f_equal; apply IH; [unfold a,b in *; lia|].
      intros i I; specialize (H (S i) ltac:(simpl; lia)); cbn [nth] in H.
      rewrite offset_tail in H by lia; rewrite <- (piece_width V p) in H; fold a in H;
        now rewrite <- Nat.add_assoc.
    + intros E; apply split_equal in E as [A C]; auto.
      intros [|i] I; cbn [nth].
      * cbn [offset before]; rewrite Nat.add_0_r, <- (piece_width V p); exact A.
      * cbn [length] in I; rewrite offset_tail by lia; rewrite <- (piece_width V p), Nat.add_assoc.
        apply (proj2 (IH (start+length a) ltac:(unfold a,b in *; lia)) C i); lia.
Qed.

Definition slot_test w text target value v (ps : list (option token)) i :=
  let pos := target+offset v ps i in
  match nth i ps None with
  | None => range_query w text pos value v
  | Some t => token_word t =? token_word (nth pos text (rank_token 0))
  end.

Definition row_check w text target target_len value value_len ps :=
  (offset value_len ps (length ps) =? target_len) &&
  forallb (slot_test w text target value value_len ps) (seq 0 (length ps)).

Lemma test_piece w text target value V ps i :
  PRAMNames.fits w text -> 0<length V -> value+length V<=length text ->
  slice text value (length V)=V ->
  target+offset (length V) ps (length ps)<=length text -> i<length ps ->
  (slot_test w text target value (length V) ps i = true <->
   slice text (target+offset (length V) ps i) (width (length V) (nth i ps None)) =
   piece V (nth i ps None)).
Proof.
  intros F Vpos Vbound VE Bound I; pose proof (offset_split_bound (length V) ps i I) as L.
  unfold slot_test; destruct (nth i ps None) as [t|]; cbn [width piece] in *.
  - rewrite Nat.eqb_eq, slice_one with (d:=rank_token 0) by lia.
    split; intro E; [apply token_word_inj in E|]; congruence.
  - rewrite range_query_correct by (assumption || lia); now rewrite VE.
Qed.

Theorem row_check_spec w text target value ps V T :
  PRAMNames.fits w text -> 0<length V ->
  target+length T<=length text -> slice text target (length T)=T ->
  value+length V<=length text -> slice text value (length V)=V ->
  (row_check w text target (length T) value (length V) ps = true <->
    flat_map (piece V) ps = T).
Proof.
  intros F VP TB TE VB VE; unfold row_check.
  rewrite andb_true_iff, Nat.eqb_eq, forallb_forall.
  destruct (Nat.eq_dec (offset (length V) ps (length ps)) (length T)) as [L|N].
  - assert (B : target+length (flat_map (piece V) ps)<=length text) by (rewrite <- offset_total; lia).
    pose proof (covered_pieces text V ps target B) as E.
    rewrite <- offset_total, L, TE in E.
    split.
    + intros [_ Q]; symmetry; apply E; intros i I.
      apply test_piece with (w:=w) (value:=value); auto; try lia.
      apply Q, in_seq; lia.
    + intros Q; split; auto; intros i I; apply in_seq in I.
      apply test_piece with (V:=V); auto; try lia. apply E; [symmetry; assumption|lia].
  - rewrite offset_total in N; split; [intros [H _]; rewrite offset_total in H; contradiction|].
    intro E; rewrite E in N; contradiction.
Qed.

Corollary prepared_substitution w text target value b v T :
  PRAMNames.fits w text -> closed 0 v ->
  target+size T<=length text -> slice text target (size T)=Intervals.prefix T ->
  value+size v<=length text -> slice text value (size v)=Intervals.prefix v ->
  (row_check w text target (size T) value (size v) (pattern 0 b)=true <->
   substitute 0 v b = T).
Proof.
  intros F C TB TE VB VE; rewrite <- (prefix_length T), <- (prefix_length v) in *.
  rewrite (row_check_spec _ _ _ _ _ _ _ F) by (try assumption; rewrite prefix_length; destruct v; simpl; lia).
  rewrite pattern_substitution by assumption; split; [apply prefix_inj|intros ->; reflexivity].
Qed.
