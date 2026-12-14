From Stdlib Require Import List Arith.PeanoNat Lia.
From PTSrk.ExplicitPTS Require Import ClosedTarget.
Import ListNotations.

Inductive token := rank_token (r : nat) | global_token (i : nat)
  | index_token (k : nat) | binary_token (tag : op).
Fixpoint prefix (t : tree) : list token :=
  match t with
  | rank r => [rank_token r] | symbol i => [global_token i]
  | index k => [index_token k]
  | node o a b => binary_token o :: prefix a ++ prefix b end.

Lemma prefix_length t : length (prefix t) = size t.
Proof. induction t; simpl; rewrite ?length_app; lia. Qed.

(** Prefix trees are self-delimiting, including a tree followed by
    arbitrary, possibly different suffixes. *)
Lemma prefix_delimited t : forall u xs ys,
  prefix t ++ xs = prefix u ++ ys -> t = u /\ xs = ys.
Proof.
  induction t; destruct u; intros xs ys H; simpl in H; try discriminate;
    injection H as E R; subst; auto.
  rewrite <- !app_assoc in R; apply IHt1 in R as [-> R].
  apply IHt2 in R as [-> ->]; auto.
Qed.

Lemma prefix_inj t u : prefix t = prefix u -> t = u.
Proof.
  intro E; pose proof (prefix_delimited t u [] []) as H; rewrite !app_nil_r in H; tauto.
Qed.

(** One record for each body token. In an indexed input its absolute
    binder depth is available for a pointwise comparison with the depth
    of the root. A record is either a one-token literal or a hole. *)
Fixpoint pattern (k : nat) (b : tree) : list (option token) :=
  match b with
  | rank r => [Some (rank_token r)] | symbol i => [Some (global_token i)]
  | index i => match Nat.compare i k with
      | Eq => [None] | Lt => [Some (index_token i)] | Gt => [Some (index_token (pred i))] end
  | node o a b => Some (binary_token o) :: pattern k a ++ pattern (under o k) b end.

Definition piece (V : list token) (p : option token) :=
  match p with Some t => [t] | None => V end.

Lemma pattern_substitution b : forall k v, closed 0 v ->
  flat_map (piece (prefix v)) (pattern k b) = prefix (substitute k v b).
Proof.
  induction b; intros j v C; simpl; auto.
  - destruct (k ?= j); simpl; rewrite ?app_nil_r, ?lift_closed by assumption; reflexivity.
  - rewrite flat_map_app, IHb1, IHb2 by assumption; reflexivity.
Qed.

Lemma pattern_size b : forall k, length (pattern k b) = size b.
Proof.
  induction b; simpl; intros; auto.
  - destruct (k ?= k0); reflexivity.
  - rewrite length_app, IHb1, IHb2; reflexivity.
Qed.

Definition width (v : nat) (p : option token) :=
  match p with Some _ => 1 | None => v end.
Definition sum := fold_right Nat.add 0.
Lemma total_width V ps :
  sum (map (width (length V)) ps) = length (flat_map (piece V) ps).
Proof.
  induction ps as [|[t|] ps IH]; simpl; auto.
  rewrite length_app; lia.
Qed.

(** A block name comparison denotes exact equality of these two ranges
    in the logical token array. Bounds are checked as part of the test. *)
Definition range_match (text : list token) start (part : list token) :=
  start + length part <= length text /\ firstn (length part) (skipn start text) = part.

Fixpoint comparisons (text V : list token) (ps : list (option token)) (start : nat) : Prop :=
  match ps with
  | [] => start = length text
  | p :: rest => range_match text start (piece V p) /\
      comparisons text V rest (start + width (length V) p) end.

Lemma piece_width V p : length (piece V p) = width (length V) p.
Proof. destruct p; reflexivity. Qed.

Lemma ranges_cover text V ps : forall start, start <= length text ->
  (comparisons text V ps start <-> skipn start text = flat_map (piece V) ps).
Proof.
  induction ps as [|p ps IH]; simpl; intros start L.
  - split; [intros ->; apply skipn_all | intro E; apply (f_equal (@length _)) in E;
      rewrite length_skipn in E; simpl in E; lia].
  - unfold range_match; rewrite <- (piece_width V p).
    set (part := piece V p); split.
    + intros [[B K] R]; rewrite IH in R by lia.
      rewrite <- (firstn_skipn (length part) (skipn start text)), K, skipn_skipn.
      replace (length part + start) with (start + length part) by lia; now rewrite R.
    + intros E; assert (B : start + length part <= length text).
      { apply (f_equal (@length _)) in E; rewrite length_skipn, length_app in E; lia. }
      split; [split; [exact B|] | apply IH; [exact B|]].
      * rewrite E, firstn_app, firstn_all, Nat.sub_diag; simpl; apply app_nil_r.
      * replace (start + length part) with (length part + start) by lia.
        rewrite <- skipn_skipn, E, skipn_app, skipn_all, Nat.sub_diag; reflexivity.
Qed.

Theorem batch_comparison b T V : closed 0 V ->
  (comparisons (prefix T) (prefix V) (pattern 0 b) 0 <-> substitute 0 V b = T).
Proof.
  intros C; rewrite ranges_cover by lia; simpl; rewrite pattern_substitution by assumption.
  split; [intro E; apply prefix_inj; symmetry; exact E | intros ->; reflexivity].
Qed.
