From Stdlib Require Import Arith.PeanoNat Lists.List Lia.
From PTSrk.ExplicitPTS Require Import BlockNames.
From PTSrk.ExplicitPTS.research Require Import SparseSeams RadixGroups.
Import ListNotations.
Set Implicit Arguments.

(** A piece is a source offset and a length. A marker is a singleton in
    the common backing bank. Offsets beyond the bank read the padding token. *)
Definition piece := (nat * nat)%type.
Definition view := list piece.
Definition widths (v : view) := map (@snd nat nat) v.
Definition extent (v : view) := fold_right Nat.add 0 (widths v).

Section Bank.
Variable bank : list nat.
Variable padding : nat.

Definition literal (i : nat) := nth i bank padding.
Definition canonical (i : nat) := Nat.min i (length bank).

Lemma canonical_literal i k : literal (canonical i + k) = literal (i+k).
Proof.
  unfold canonical, literal. destruct (Nat.le_gt_cases i (length bank)) as [L|G].
  - now rewrite Nat.min_l.
  - rewrite Nat.min_r by lia. now rewrite !nth_overflow by lia.
Qed.

Fixpoint token_at (v : view) (origin pos : nat) : nat :=
  match v with
  | [] => padding
  | (src,len)::tl => if pos <? origin+len
                    then literal (src + (pos-origin))
                    else token_at tl (origin+len) pos
  end.

(** Locate the source interval when an entire window fits in one piece. *)
Fixpoint alias (v : view) (origin pos w : nat) : option nat :=
  match v with
  | [] => None
  | (src,len)::tl =>
      if pos <? origin+len then
        if pos+w <=? origin+len then Some (src + (pos-origin)) else None
      else alias tl (origin+len) pos w
  end.

Lemma alias_tokens v : forall origin pos w a,
  origin <= pos -> alias v origin pos w = Some a ->
  forall k, k < w -> token_at v origin (pos+k) = literal (a+k).
Proof.
  induction v as [|[src len] tl IH]; intros z i w a Base E k K; cbn [alias] in E; try discriminate.
  cbn [token_at]. destruct (i <? z+len) eqn:B;
    [apply Nat.ltb_lt in B|apply Nat.ltb_ge in B].
  - destruct (i+w <=? z+len) eqn:D; [apply Nat.leb_le in D|discriminate].
    injection E as <-. rewrite (proj2 (Nat.ltb_lt (i+k) (z+len)) ltac:(lia)).
    f_equal; lia.
  - rewrite (proj2 (Nat.ltb_ge (i+k) (z+len)) ltac:(lia)). eapply IH; eauto.
Qed.

Lemma fitting_has_alias v : forall z i w,
  0<w -> z<=i -> fits_piece z (widths v) i (i+w) ->
  exists a, alias v z i w = Some a.
Proof.
  induction v as [|[src len] tl IH]; intros z i w W I [s [e [M [L H]]]].
  - contradiction.
  - cbn [widths map snd pieces] in M; destruct M as [M|M].
    + injection M as <- <-. cbn [alias].
      rewrite (proj2 (Nat.ltb_lt i (z+len)) ltac:(lia)), (proj2 (Nat.leb_le (i+w) (z+len)) ltac:(lia)); eauto.
    + pose proof (pieces_lower _ _ _ _ M) as B. cbn [alias].
      rewrite (proj2 (Nat.ltb_ge i (z+len)) ltac:(lia)). apply IH; try lia.
      exists s,e; auto.
Qed.

Variable views : list view.

(** Original windows have arbitrary offsets. View windows are aligned and
    indexed by block number. *)
Inductive site := Original (pos : nat) | Window (id block : nat).

Definition site_equal (a b : site) : {a=b}+{a<>b}.
Proof. decide equality; apply Nat.eq_dec. Defined.
Definition pair_equal (a b : nat*nat) : {a=b}+{a<>b}.
Proof. decide equality; apply Nat.eq_dec. Defined.

Definition get_view id : view := nth id views [].
Definition fits w s :=
  match s with Original _ => True
  | Window id block => id < length views /\ S block * w <= extent (get_view id)
  end.

Definition token w s k :=
  match s with Original i => literal (i+k)
  | Window id block => token_at (get_view id) 0 (block*w+k)
  end.

Definition same w s t := forall k, k<w -> token w s k = token w t k.

Definition resolve w s :=
  match s with
  | Original p => Original (canonical p)
  | Window id i => match alias (get_view id) 0 (i*w) w with
                   | Some p => Original (canonical p) | None => s end
  end.

Definition sites w :=
  map Original (seq 0 (S (length bank))) ++
  flat_map (fun id => map (Window id) (crossing_blocks 0 (widths (get_view id)) w))
           (seq 0 (length views)).

Lemma original_site w p : In (Original (canonical p)) (sites w).
Proof.
  apply in_or_app; left; apply in_map, in_seq.
  unfold canonical; pose proof (Nat.le_min_r p (length bank)); lia.
Qed.

Lemma resolve_in w s : 0<w -> fits w s -> In (resolve w s) (sites w).
Proof.
  intros W F; destruct s as [p|id i]; [apply original_site|].
  destruct F as [I Bound]. unfold resolve.
  destruct (alias (get_view id) 0 (i*w) w) as [p|] eqn:E; [apply original_site|].
  apply in_or_app; right; apply in_flat_map; exists id; split; [apply in_seq;lia|].
  apply in_map. apply (proj2 (crossing_blocks_exact _ _ _ _ W)).
  destruct (pieces_or_seam (widths (get_view id)) 0 (i*w) (S i*w) ltac:(lia) ltac:(nia) Bound) as [P|C]; auto.
  replace (S i*w) with (i*w+w) in P by lia.
  destruct (@fitting_has_alias (get_view id) 0 (i*w) w W (Nat.le_0_l _) P) as [a A]; congruence.
Qed.

Lemma resolve_spec w s : same w (resolve w s) s /\ (fits w s -> fits w (resolve w s)).
Proof.
  destruct s as [p|id i]; [split; [intros k K;apply canonical_literal|tauto]|].
  unfold resolve; destruct (alias (get_view id) 0 (i*w) w) as [p|] eqn:E.
  - split; [|exact (fun _=>I)]. intros k K. unfold token.
    rewrite canonical_literal. symmetry. eapply alias_tokens; [lia|exact E|exact K].
  - split; [intros k K;reflexivity|auto].
Qed.

Definition child w s (right : bool) :=
  match s with
  | Original pos => Original (pos + if right then w else 0)
  | Window id i => Window id (2*i + if right then 1 else 0)
  end.

Lemma child_fits w s d : fits (2*w) s -> fits w (child w s d).
Proof. destruct s,d; cbn [fits child]; intuition nia. Qed.

Lemma child_token w s d k : token w (child w s d) k =
  token (2*w) s ((if d then w else 0)+k).
Proof. destruct s,d; cbn [token child]; f_equal; nia. Qed.

Lemma same_halves w s t : same (2*w) s t <->
  same w (child w s false) (child w t false) /\
  same w (child w s true) (child w t true).
Proof.
  unfold same. split.
  - intro E; split; intros k K; rewrite !child_token; apply E; cbn; lia.
  - intros [L R] k K; destruct (Nat.lt_ge_cases k w) as [S|B].
    + specialize (L k S); now rewrite !child_token in L.
    + specialize (R (k-w) ltac:(lia)). rewrite !child_token in R.
      replace (w+(k-w)) with k in R by lia; exact R.
Qed.

Definition table := list (site * nat).
Fixpoint read_name (rows : table) (s : site) :=
  match rows with [] => 0
  | (t,n)::tl => if site_equal s t then n else read_name tl s
  end.

Lemma read_mapped f keys s : In s keys ->
  read_name (map (fun t => (t,f t)) keys) s = f s.
Proof.
  induction keys as [|a tl IH];cbn;[tauto|].
  destruct (site_equal s a) as [->|N];[auto|]. intros [E|I];[congruence|auto].
Qed.

Definition read w rows s := read_name rows (resolve w s).
Definition successors w rows s :=
  (read w rows (child w s false), read w rows (child w s true)).

(** Ranking policy is shared over original and mixed windows. [name]
    supplies the first matching dictionary index. Any batched ranking with
    the same equality classes can replace it. *)
Definition rank_policy := list (nat*nat) -> nat*nat -> nat.
Definition exact_ranks (rank : rank_policy) :=
  forall keys a b, In a keys -> In b keys -> (rank keys a = rank keys b <-> a=b).
Definition index_rank : rank_policy := fun keys a => BlockNames.name pair_equal a keys.
Lemma index_rank_exact : exact_ranks index_rank.
Proof. unfold exact_ranks, index_rank; intros; now apply BlockNames.name_exact. Qed.

Fixpoint build (rank : rank_policy) j : table :=
  match j with
  | 0 => map (fun s => (s,token 1 s 0)) (sites 1)
  | S k => let w:=2^k in let old := build rank k in
           let current := sites (2*w) in
           let pairs := successors w old in
           let keys := map pairs current in
           map (fun s => (s,rank keys (pairs s))) current
  end.

Lemma same_resolved w s t :
  same w (resolve w s) (resolve w t) <-> same w s t.
Proof.
  destruct (resolve_spec w s) as [S _], (resolve_spec w t) as [T _].
  split; intros E k K; specialize (E k K); specialize (S k K); specialize (T k K); congruence.
Qed.

Theorem sparse_names_exact rank : exact_ranks rank ->
  forall j s t, fits (2^j) s -> fits (2^j) t ->
  (read (2^j) (build rank j) s = read (2^j) (build rank j) t
   <-> same (2^j) s t).
Proof.
  intros R j; unfold exact_ranks in R; induction j as [|j IH]; intros s t F G.
  - cbn [Nat.pow build]. unfold read; rewrite !read_mapped by (apply resolve_in; auto; lia).
    rewrite <- same_resolved; unfold same.
    split; [intros E k K;replace k with 0 by lia;exact E|intros E;apply E;lia].
  - set (w:=2^j) in *. change (fits (2*w) s) in F; change (fits (2*w) t) in G.
    assert (W: 0 < 2*w) by (unfold w; pose proof (Nat.pow_nonzero 2 j ltac:(lia));nia).
    cbn [build]; change (2^j) with w.
    change (2^S j) with (2*w). unfold read at 1 2.
    rewrite !read_mapped by (apply resolve_in;assumption).
    rewrite R by (apply in_map, resolve_in;assumption).
    rewrite <- same_resolved, same_halves. unfold successors.
    pose proof (proj2 (resolve_spec _ _) F) as A.
    pose proof (proj2 (resolve_spec _ _) G) as B.
    rewrite <- !IH by (apply child_fits; assumption).
    split; [intros E;injection E;auto|intros [-> ->];reflexivity].
Qed.

Definition view_string w id :=
  map (token w (Window id 0)) (seq 0 w).

Lemma same_root w i k : same w (Window i 0) (Window k 0) <->
  view_string w i = view_string w k.
Proof.
  unfold same,view_string. split.
  - intro E;apply map_ext_in;intros x H;apply E;apply in_seq in H;lia.
  - intros E x H.
    pose proof (f_equal (fun xs => nth_error xs x) E) as F;cbn in F.
    rewrite !nth_error_map, nth_error_seq in F.
    rewrite (proj2 (Nat.ltb_lt x w) H) in F;cbn in F.
    now injection F.
Qed.

Definition root_name rank j id := read (2^j) (build rank j) (Window id 0).

Theorem sparse_roots_exact rank : exact_ranks rank -> forall j i k,
  i < length views -> k < length views ->
  2^j <= extent (get_view i) -> 2^j <= extent (get_view k) ->
  (root_name rank j i = root_name rank j k <-> view_string (2^j) i = view_string (2^j) k).
Proof.
  intros R j i k I K U V;unfold root_name.
  rewrite sparse_names_exact by (try exact R;unfold fits;cbn [Nat.mul];lia).
  apply same_root.
Qed.

Corollary computed_roots_exact j i k :
  i < length views -> k < length views ->
  2^j <= extent (get_view i) -> 2^j <= extent (get_view k) ->
  (root_name index_rank j i = root_name index_rank j k <->
   view_string (2^j) i = view_string (2^j) k).
Proof. apply sparse_roots_exact, index_rank_exact. Qed.


Definition piece_text (p : piece) :=
  map (fun k => literal (fst p+k)) (seq 0 (snd p)).
Definition materialize (v : view) := flat_map piece_text v.

Lemma materialize_length v : length (materialize v) = extent v.
Proof.
  induction v as [|[src len] tl IH]; cbn [materialize flat_map extent widths fold_right map snd];
    [reflexivity|]. rewrite length_app;unfold piece_text;rewrite length_map,length_seq. exact (f_equal (Nat.add len) IH).
Qed.

Lemma sample_shift {A} (f : nat -> A) z n :
  map f (seq z n) = map (fun k => f (z+k)) (seq 0 n).
Proof.
  induction n;[reflexivity|]. rewrite !seq_S,!map_app,IHn.
  cbn;reflexivity.
Qed.

Lemma materialize_exact v : forall z,
  map (token_at v z) (seq z (extent v)) = materialize v.
Proof.
  induction v as [|[src len] tl IH];intro z;[reflexivity|].
  change (map (token_at ((src,len)::tl) z) (seq z (len+extent tl)) =
          piece_text (src,len) ++ materialize tl).
  rewrite seq_app,map_app. f_equal.
  - rewrite (sample_shift (token_at ((src,len)::tl) z) z len). unfold piece_text;cbn [fst snd]. apply map_ext_in;intros k K;apply in_seq in K.
    cbn [token_at fst]; rewrite (proj2 (Nat.ltb_lt (z+k) (z+len)) ltac:(lia)).
    f_equal;lia.
  - rewrite <- (IH (z+len)). apply map_ext_in;intros k K;apply in_seq in K.
    cbn [token_at];rewrite (proj2 (Nat.ltb_ge k (z+len)) ltac:(lia));reflexivity.
Qed.

Lemma full_view_string id w : w = extent (get_view id) ->
  view_string w id = materialize (get_view id).
Proof.
  intros ->;unfold view_string;change (map (token_at (get_view id) 0) (seq 0 (extent (get_view id))) = materialize (get_view id)).
  apply materialize_exact.
Qed.

Definition pad_view (w : nat) (v : view) : view :=
  v ++ [(length bank,w-extent v)].

Lemma extent_app (u v:view) : extent (u++v) = extent u + extent v.
Proof. induction u as [|[a l] tl IH];[reflexivity|].
  change (l+extent (tl++v) = l+extent tl+extent v);lia.
Qed.

Lemma padded_extent w v : extent v<=w -> extent (pad_view w v)=w.
Proof.
  intro L;unfold pad_view;rewrite extent_app.
  change (extent v+((w-extent v)+0)=w);lia.
Qed.

Lemma padded_contents w v : materialize (pad_view w v) =
  materialize v ++ repeat padding (w-extent v).
Proof.
  unfold pad_view,materialize;rewrite flat_map_app. f_equal.
  cbn [flat_map];rewrite app_nil_r. unfold piece_text;cbn [fst snd].
  remember (w-extent v) as n;clear Heqn.
  induction n as [|n IH];[reflexivity|].
  rewrite seq_S,map_app,IH. cbn [repeat map]. rewrite repeat_cons. f_equal;unfold literal;rewrite nth_overflow by lia;reflexivity.
Qed.

Definition piece_count := fold_right Nat.add 0 (map (@length piece) views).
Lemma lengths_by_index {A} (xs:list A) (d:A) (f:A->nat) :
  fold_right Nat.add 0 (map (fun i=> f(nth i xs d)) (seq 0 (length xs))) =
  fold_right Nat.add 0 (map f xs).
Proof.
  induction xs as [|a tl IH];[reflexivity|].
  cbn [length seq map fold_right nth];rewrite <-seq_shift,map_map;cbn [nth];now rewrite IH.
Qed.

Lemma flat_length_bound {A B} (ks:list A) (f:A->list B) bound :
  (forall k,In k ks -> length(f k)<=bound k) ->
  length(flat_map f ks) <= fold_right Nat.add 0 (map bound ks).
Proof.
  induction ks as [|a tl IH];intro H;[reflexivity|].
  cbn [flat_map map fold_right];rewrite length_app;apply Nat.add_le_mono.
  - apply H;now left.
  - apply IH;intros;apply H;now right.
Qed.

Theorem sparse_row_bound j :
  length (sites (2^j)) <= S(length bank) + piece_count.
Proof.
  unfold sites;rewrite length_app,length_map,length_seq;apply Nat.add_le_mono_l.
  unfold piece_count. eapply Nat.le_trans. 2: apply Nat.eq_le_incl, (lengths_by_index views [] (@length piece)).
  apply flat_length_bound;intros k K;rewrite length_map.
  destruct (dyadic_crossing_count (widths (get_view k)) 0 j) as [_ B].
  rewrite seam_count in B;unfold widths in B;rewrite length_map in B;eapply Nat.le_trans;[exact B|apply Nat.le_pred_l].
Qed.

End Bank.

Theorem padded_pair_exact bank padding rank j l r :
  exact_ranks rank -> extent l<=2^j -> extent r<=2^j ->
  let vs := [pad_view bank (2^j) l; pad_view bank (2^j) r] in
  (extent l = extent r /\
   root_name bank padding vs rank j 0 = root_name bank padding vs rank j 1
   <-> materialize bank padding l = materialize bank padding r).
Proof.
  intros Policy L R vs.
  assert (SL: extent (get_view vs 0) = 2^j) by (apply padded_extent;exact L).
  assert (SR: extent (get_view vs 1) = 2^j) by (apply padded_extent;exact R).
  rewrite sparse_roots_exact by (try exact Policy;try (unfold vs;cbn;lia);lia).
  rewrite !full_view_string by congruence.
  unfold get_view,vs;cbn [nth].
  rewrite !padded_contents.
  split.
  - intros [Len Eq]. rewrite Len in Eq. now apply app_inv_tail in Eq.
  - intro E;assert (Same:extent l=extent r).
    { rewrite <- (materialize_length bank padding l), <- (materialize_length bank padding r);now rewrite E. }
    split;[exact Same|now rewrite E,Same].
Qed.


Corollary radix_sparse_roots_exact bank padding views j i k :
  i < length views -> k < length views ->
  2^j <= extent (get_view views i) -> 2^j <= extent (get_view views k) ->
  (root_name bank padding views radix_pair_rank j i =
   root_name bank padding views radix_pair_rank j k <->
   view_string bank padding views (2^j) i = view_string bank padding views (2^j) k).
Proof. apply sparse_roots_exact; exact radix_pair_rank_exact. Qed.

Corollary radix_padded_pair_exact bank padding j l r :
  extent l<=2^j -> extent r<=2^j ->
  let vs := [pad_view bank (2^j) l; pad_view bank (2^j) r] in
  (extent l = extent r /\
   root_name bank padding vs radix_pair_rank j 0 = root_name bank padding vs radix_pair_rank j 1
   <-> materialize bank padding l = materialize bank padding r).
Proof. apply padded_pair_exact; exact radix_pair_rank_exact. Qed.

Print Assumptions alias_tokens.
Print Assumptions sparse_names_exact.
Print Assumptions computed_roots_exact.
Print Assumptions sparse_row_bound.
Print Assumptions radix_sparse_roots_exact.
Print Assumptions radix_padded_pair_exact.
