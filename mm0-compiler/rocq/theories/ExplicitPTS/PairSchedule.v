From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import ClosedTarget Intervals.
Import ListNotations.

(** Indexed loads of pattern tokens and range comparisons below have
    the array/table semantics of section 5. Count passes over a complete
    binary tree; all vertices at the same level have distinct destinations. *)
Inductive lanes (A : Type) := leaf (a : A) | fork (l r : lanes A).
Arguments leaf {_} _.
Arguments fork {_} _ _.

Fixpoint load_lanes {A} (read : nat -> A) h base :=
  match h with
  | 0 => leaf (read base)
  | S k => fork (load_lanes read k base) (load_lanes read k (base + 2^k)) end.

Fixpoint active {A} (row : lanes (option A)) :=
  match row with
  | leaf None => [] | leaf (Some p) => [p]
  | fork l r => active l ++ active r end.

Lemma split_span {A} k : forall h (xs : list A),
  firstn (k+h) xs = firstn k xs ++ firstn h (skipn k xs).
Proof. induction k; intros h xs; simpl; auto; destruct xs; simpl; [now destruct h|f_equal; auto]. Qed.

Lemma loaded_range {A} (ps : list A) h : forall i,
  active (load_lanes (nth_error ps) h i) = firstn (2^h) (skipn i ps).
Proof.
  induction h; intros i; simpl.
  - pose proof (nth_error_skipn i ps 0) as E; rewrite Nat.add_0_r in E; rewrite <- E.
    destruct (skipn i ps); reflexivity.
  - rewrite !IHh, Nat.add_0_r, split_span.
    replace (i+2^h) with (2^h+i) by lia; now rewrite skipn_skipn.
Qed.

Definition body_row (ps : list (option token)) :=
  load_lanes (nth_error ps) (Nat.log2_up (length ps)) 0.
Lemma all_body_tokens ps : active (body_row ps) = ps.
Proof.
  unfold body_row; rewrite loaded_range; simpl; apply firstn_all2.
  destruct (length ps) as [|n]; [lia | apply Nat.log2_up_le_pow2; lia].
Qed.

Fixpoint hole_position (ps : list (option token)) : option nat :=
  match ps with [] => None | None :: _ => Some 0
  | Some _ :: rest => option_map S (hole_position rest) end.

Definition combine (l : nat * option nat) (r : nat * option nat) :=
  (fst l + fst r, match snd l with Some p => Some p
                 | None => option_map (Nat.add (fst l)) (snd r) end).

Lemma hole_position_app xs ys :
  (length (xs ++ ys), hole_position (xs ++ ys)) =
  combine (length xs,hole_position xs) (length ys,hole_position ys).
Proof.
  induction xs as [|[t|] xs IH]; cbn [length app hole_position combine fst snd];
    try (destruct (hole_position ys); reflexivity); rewrite length_app; try reflexivity.
  injection IH as _ IH; rewrite IH; destruct (hole_position xs), (hole_position ys); reflexivity.
Qed.

Lemma body_first b : forall k, hole_position (pattern k b) = first k b.
Proof.
  induction b; intros j; simpl; auto.
  - destruct (Nat.compare_spec k j) as [->|L|L]; simpl;
    [rewrite Nat.eqb_refl | rewrite (proj2 (Nat.eqb_neq k j) ltac:(lia)) ..]; reflexivity.
  - pose proof (f_equal snd (hole_position_app (pattern j b1) (pattern (under o j) b2))) as E.
    cbn [combine fst snd] in E; rewrite E, IHb1, IHb2, pattern_size.
    destruct (first j b1), (first (under o j) b2); reflexivity.
Qed.

Fixpoint locate (row : lanes (option (option token))) : nat * option nat :=
  match row with
  | leaf None => (0,None) | leaf (Some None) => (1,Some 0)
  | leaf (Some (Some _)) => (1,None) | fork l r => combine (locate l) (locate r) end.
Lemma locate_spec row : locate row = (length (active row),hole_position (active row)).
Proof.
  induction row as [[ [t|] |]|l IH r J]; simpl; auto; rewrite IH,J; symmetry; apply hole_position_app.
Qed.

Inductive offsets := slot (p : option (option token)) | branch (width : nat) (l r : offsets).
Definition output_size v plan :=
  match plan with slot None => 0 | slot (Some p) => width v p | branch w _ _ => w end.

Fixpoint measure (v : nat) (row : lanes (option (option token))) : offsets :=
  match row with
  | leaf p => slot p
  | fork l r => let x := measure v l in let y := measure v r in
      branch (output_size v x + output_size v y) x y end.

Lemma measure_spec V row :
  output_size (length V) (measure (length V) row) = length (flat_map (piece V) (active row)).
Proof.
  induction row as [[p|]|l IH r J]; simpl; auto.
  - rewrite app_nil_r; apply eq_sym, piece_width.
  - rewrite flat_map_app, length_app, IH, J; reflexivity.
Qed.

Definition token_eq (x y : token) : {x=y}+{x<>y}.
Proof. decide equality; auto using Nat.eq_dec, op_eq. Defined.

(** Denotation of a lookup in the preprocessed equality table. One of the
    two intervals is a singleton token or the previously selected candidate.
    The actual equality does not depend on a probabilistic hash. *)
Definition query text base part :=
  (base + length part <=? length text) &&
  (if list_eq_dec token_eq (firstn (length part) (skipn base text)) part then true else false).
Lemma query_spec text base part : query text base part = true <-> range_match text base part.
Proof.
  unfold query, range_match; rewrite Bool.andb_true_iff, Nat.leb_le.
  destruct (list_eq_dec _ _ _); intuition congruence.
Qed.

Fixpoint check_slots text V base plan :=
  match plan with
  | slot None => true | slot (Some p) => query text base (piece V p)
  | branch _ l r => check_slots text V base l &&
      check_slots text V (base + output_size (length V) l) r end.

Lemma split_equal {A} (a b x y : list A) :
  length a = length x -> a ++ b = x ++ y -> a = x /\ b = y.
Proof.
  revert x; induction a; intros [|t x] L E; simpl in *; try discriminate; auto.
  injection E as -> R; apply IHa in R; [intuition congruence | lia].
Qed.

Lemma ranges_append text start a b :
  range_match text start (a++b) <->
  range_match text start a /\ range_match text (start + length a) b.
Proof.
  unfold range_match; rewrite length_app, split_span, skipn_skipn.
  replace (length a + start) with (start + length a) by lia.
  split.
  - intros [L E]; assert (H : length (firstn (length a) (skipn start text)) = length a)
      by (rewrite length_firstn, length_skipn, Nat.min_l; lia).
    destruct (split_equal _ _ _ _ H E) as [K R]; repeat split; try assumption; try lia.
  - intros [[_ ->] [B ->]]; split; [lia | reflexivity].
Qed.

Lemma slots_spec text V row : forall start, start <= length text ->
  start + output_size (length V) (measure (length V) row) <= length text ->
  (check_slots text V start (measure (length V) row) = true <->
    range_match text start (flat_map (piece V) (active row))).
Proof.
  induction row as [[p|]|l IH r J]; intros start L B; cbn [check_slots measure active].
  - simpl; rewrite app_nil_r; apply query_spec.
  - unfold range_match; simpl; intuition auto with arith.
  - cbn [measure output_size] in B; rewrite Bool.andb_true_iff, IH, J by lia.
    rewrite measure_spec, flat_map_app, ranges_append; reflexivity.
Qed.

Definition compare_lanes row T V :=
  let slots := measure (size V) row in
  (output_size (size V) slots =? size T) && check_slots (prefix T) (prefix V) 0 slots.
Definition compare_row b := compare_lanes (body_row (pattern 0 b)).
Theorem compare_row_spec b T V : closed 0 V ->
  (compare_row b T V = true <-> substitute 0 V b = T).
Proof.
  intro C; unfold compare_row, compare_lanes; rewrite <- (prefix_length V), <- (prefix_length T).
  rewrite Bool.andb_true_iff, Nat.eqb_eq; set (row := body_row _).
  pose proof (measure_spec (prefix V) row) as W.
  pose proof (slots_spec (prefix T) (prefix V) row 0 ltac:(lia)) as K.
  rewrite W in *; unfold row in *; rewrite all_body_tokens, pattern_substitution in * by assumption.
  unfold range_match in K; simpl in K.
  split.
  - intros [L H]; apply prefix_inj; symmetry; apply K in H; try lia.
    destruct H as [_ H]; rewrite L, firstn_all in H; exact H.
  - intros E; rewrite E in *; split; [reflexivity|]; apply K; auto with arith.
    rewrite firstn_all; auto.
Qed.

Definition indexed_pair b T :=
  let row := body_row (pattern 0 b) in
  match snd (locate row) with
  | None => if compare_lanes row T (rank 0) then always else never
  | Some p => match subtree T p with
    | None => never
    | Some v => if closed_dec 0 v then
      if compare_lanes row T v then required p v else never else never end
  end.

Theorem indexed_pair_agrees b T : indexed_pair b T = classify b T.
Proof.
  assert (K : forall v, closed 0 v -> compare_row b T v = fits 0 v b T).
  { intros v C; apply Bool.eq_true_iff_eq.
    rewrite compare_row_spec, fits_spec by assumption; reflexivity. }
  unfold indexed_pair, classify; fold (compare_row b); rewrite locate_spec, all_body_tokens; simpl.
  rewrite body_first; destruct (first 0 b) as [p|]; [|now rewrite K by exact I].
  destruct (subtree T p) as [v|]; [|reflexivity]; destruct (closed_dec 0 v); auto.
  now rewrite K by assumption.
Qed.

Fixpoint vertices {A} (r : lanes A) :=
  match r with leaf _ => 1 | fork l r => S (vertices l + vertices r) end.
Fixpoint levels {A} (r : lanes A) :=
  match r with leaf _ => 1 | fork l r => S (Nat.max (levels l) (levels r)) end.

Lemma loaded_vertices {A} (read : nat -> A) h : forall i,
  S (vertices (load_lanes read h i)) = 2 * 2^h.
Proof. induction h; intros i; simpl; [lia|]; specialize (IHh i) as L; specialize (IHh (i+2^h)); lia. Qed.
Lemma loaded_levels {A} (read : nat -> A) h : forall i,
  levels (load_lanes read h i) = S h.
Proof. induction h; simpl; intros; rewrite ?IHh, ?Nat.max_id; reflexivity. Qed.

(** Load the token lanes, reduce to the first hole, measure the widths,
    distribute starts, then conjoin the interval comparisons. Each pass
    visits a vertex once and uses a bounded number of word operations or
    preprocessed table reads there. Early rejection can omit passes. *)
Theorem pair_schedule b :
  let row := body_row (pattern 0 b) in
  5 * vertices row <= 20 * size b /\
  5 * levels row = 5 * S (Nat.log2_up (size b)).
Proof.
  cbv zeta; unfold body_row; rewrite pattern_size, loaded_levels; split; [|reflexivity].
  pose proof (loaded_vertices (nth_error (pattern 0 b)) (Nat.log2_up (size b)) 0).
  assert (P : 0 < size b) by (destruct b; simpl; lia).
  destruct (Nat.eq_dec (size b) 1) as [E|N].
  - rewrite E in *; simpl in *; lia.
  - pose proof (Nat.log2_up_spec (size b) ltac:(lia)) as [L _].
    pose proof (Nat.log2_up_pos (size b) ltac:(lia)).
    destruct (Nat.log2_up (size b)); simpl in *; lia.
Qed.
