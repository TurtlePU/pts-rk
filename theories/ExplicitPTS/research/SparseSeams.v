From Stdlib Require Import Arith.PeanoNat Lists.List Lia.
Import ListNotations.

(** Adjacent pieces in a view occupy half-open integer intervals.
    Offsets are measured in the coordinate system of that view. *)
Fixpoint pieces (base : nat) (lengths : list nat) : list (nat*nat) :=
  match lengths with
  | [] => []
  | l :: ls => (base,base+l) :: pieces (base+l) ls
  end.

Fixpoint seams (base : nat) (lengths : list nat) : list nat :=
  match lengths with
  | [] => []
  | l :: ls =>
      match ls with [] => [] | _ :: _ => (base+l) :: seams (base+l) ls end
  end.

Definition fits_piece base lengths a b :=
  exists s e, In (s,e) (pieces base lengths) /\ s <= a /\ b <= e.

Definition crosses base lengths a b :=
  exists p, In p (seams base lengths) /\ a < p < b.

Lemma pieces_lower lengths : forall base s e,
  In (s,e) (pieces base lengths) -> base <= s.
Proof.
  induction lengths as [|l ls IH]; intros z s e M; cbn in M; [contradiction|].
  destruct M as [E|M]; [inversion E; lia|].
  specialize (IH _ _ _ M); lia.
Qed.

Lemma seams_lower lengths : forall base p, In p (seams base lengths) -> base <= p.
Proof.
  induction lengths as [|l ls IH]; intros z p M; cbn in M; [contradiction|].
  destruct ls as [|q qs]; [contradiction|].
  destruct M as [E|M]; [lia|]. specialize (IH _ _ M); lia.
Qed.

Lemma pieces_do_not_cross lengths : forall base a b,
  fits_piece base lengths a b -> ~ crosses base lengths a b.
Proof.
  induction lengths as [|l ls IH]; intros z a b [s [e [M [L H]]]] [p [S I]].
  - contradiction.
  - cbn [pieces] in M; cbn [seams] in S.
    destruct ls as [|q qs]; [contradiction|].
    destruct M as [E|M]; destruct S as [E'|N].
    + inversion E; lia.
    + inversion E; subst. pose proof (seams_lower _ _ _ N); lia.
    + pose proof (pieces_lower _ _ _ _ M); lia.
    + eapply (IH (z+l) a b); [exists s,e; auto|exists p; auto].
Qed.

Lemma pieces_or_seam lengths : forall base a b, base<=a -> a<b ->
  b <= base + fold_right Nat.add 0 lengths ->
  fits_piece base lengths a b \/ crosses base lengths a b.
Proof.
  induction lengths as [|l ls IH]; intros z a b L N H; cbn [fold_right] in H.
  - lia.
  - destruct (Nat.le_gt_cases b (z+l)) as [E|E].
    + left; exists z,(z+l); split; [now left|auto].
    + destruct ls as [|q qs]; [cbn [fold_right] in H; lia|].
      destruct (Nat.lt_ge_cases a (z+l)) as [K|K].
      * right; exists (z+l); split; [now left|lia].
      * assert (H' : b <= (z+l) + fold_right Nat.add 0 (q::qs)) by lia.
        destruct (IH (z+l) a b K N H') as [[s [e [M I]]]|[p [M I]]].
        -- left; exists s,e; split; [now right|exact I].
        -- right; exists p; split; [now right|exact I].
Qed.

Theorem pure_block_criterion lengths base a b : base<=a -> a<b ->
  b <= base + fold_right Nat.add 0 lengths ->
  (fits_piece base lengths a b <-> ~ crosses base lengths a b).
Proof.
  intros L N H; split; [apply pieces_do_not_cross|].
  destruct (pieces_or_seam lengths base a b L N H); tauto.
Qed.

(** At width w, a seam exactly on a block boundary generates no block.
    Duplicate nominations from internal seams are removed. *)
Definition crossing_blocks (base : nat) (lengths : list nat) (w : nat) :=
  nodup Nat.eq_dec (map (fun p => p/w)
    (filter (fun p => negb (p mod w =? 0)) (seams base lengths))).

Lemma index_of_internal_seam w p i : 0<w ->
  (p/w=i /\ p mod w<>0 <-> i*w < p < S i*w).
Proof.
  intro W; pose proof (Nat.div_mod p w ltac:(lia)) as D.
  pose proof (Nat.mod_upper_bound p w ltac:(lia)) as R.
  split.
  - intros [E M]; rewrite E in D; nia.
  - intros [L H]; assert (E : i=p/w).
    { eapply Nat.div_unique with (r:=p-i*w); nia. }
    split; [auto|rewrite <-E in D; nia].
Qed.

Theorem crossing_blocks_exact lengths base w i : 0<w ->
  (In i (crossing_blocks base lengths w) <-> crosses base lengths (i*w) (S i*w)).
Proof.
  intro W; unfold crossing_blocks, crosses; rewrite nodup_In, in_map_iff.
  split.
  - intros [p [E M]]; apply filter_In in M as [M N].
    apply Bool.negb_true_iff, Nat.eqb_neq in N.
    exists p; split; [exact M|apply (index_of_internal_seam w p i W); auto].
  - intros [p [M I]]; apply (index_of_internal_seam w p i W) in I as [E N].
    exists p; split; [exact E|apply filter_In; split; [exact M|]].
    apply Bool.negb_true_iff, Nat.eqb_neq; exact N.
Qed.

Theorem dyadic_crossing_count lengths base j :
  NoDup (crossing_blocks base lengths (2^j)) /\
  length (crossing_blocks base lengths (2^j)) <= length (seams base lengths).
Proof.
  unfold crossing_blocks; split; [apply NoDup_nodup|].
  set (xs:=map _ (filter _ (seams base lengths))).
  apply Nat.le_trans with (m:=length xs).
  - eapply NoDup_incl_length; [apply NoDup_nodup|].
    intros x M; now apply nodup_In in M.
  - unfold xs; rewrite length_map; apply filter_length_le.
Qed.

Lemma seam_count lengths : forall base,
  length (seams base lengths) = pred (length lengths).
Proof.
  induction lengths as [|l ls IH]; intros z; [reflexivity|].
  destruct ls as [|q qs]; [reflexivity|].
  change (S (length (seams (z+l) (q::qs))) = S (length qs)); now rewrite IH.
Qed.

Theorem mixed_dyadic_block lengths j i : let w:=2^j in
  S i*w <= fold_right Nat.add 0 lengths ->
  (In i (crossing_blocks 0 lengths w) <-> ~fits_piece 0 lengths (i*w) (S i*w)).
Proof.
  intros w H; assert (W : 0<w) by (unfold w; pose proof (Nat.pow_nonzero 2 j ltac:(lia)); lia).
  rewrite crossing_blocks_exact by exact W.
  pose proof (pieces_or_seam lengths 0 (i*w) (S i*w) ltac:(lia) ltac:(nia) H) as E.
  split; [intros C P; exact (pieces_do_not_cross _ _ _ _ P C)|tauto].
Qed.

Print Assumptions pure_block_criterion.
Print Assumptions crossing_blocks_exact.
Print Assumptions dyadic_crossing_count.
Print Assumptions seam_count.
Print Assumptions mixed_dyadic_block.
