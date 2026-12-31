From Stdlib Require Import Arith.PeanoNat Lists.List Bool Lia.
From PTSrk.ExplicitPTS Require Import ClosedTarget Intervals PRAMNames BlockNames.
From PTSrk.ExplicitPTS.research Require Import AdaptiveMarker OccurrenceViews SparseViewNames RadixGroups.
Import ListNotations.
Set Implicit Arguments.

Definition bounded (n : nat) (p : nat*nat) := fst p + snd p <= n.

Lemma offsets_inside v cs : forall pos,
  Forall (fun p=>pos<=p /\ p+size v<=pos+length(flat_map(source_cell v) cs)) (offsets v pos cs).
Proof.
  induction cs as [|[x|] cs IH]; intro pos; cbn [offsets flat_map source_cell app]; [constructor| |].
  - specialize (IH (S pos)); eapply Forall_impl; [|exact IH]; cbn [length];intuition lia.
  - rewrite length_app,prefix_length,size_embed. constructor; [lia|].
    specialize (IH (pos+size v)); eapply Forall_impl; [|exact IH];intuition lia.
Qed.

Lemma pieces_inside pin sz hits : forall i last cap, pin<cap -> i<=last -> last<=cap ->
  Forall (fun p=>p<=last /\ p+sz<=last) hits ->
  Forall (bounded cap) (pieces pin sz i last hits).
Proof.
  induction hits as [|p hits IH]; intros i last cap Pin I B H; cbn [pieces].
  - constructor;[unfold bounded;cbn;lia|constructor].
  - inversion H as [|? ? [Left Right] Tail];subst.
    constructor; [unfold bounded;cbn;lia|]. constructor;[unfold bounded;cbn;lia|].
    apply IH; assumption.
Qed.

Definition view_of v t pos pin := pieces pin (size v) pos (pos+size t) (matches v (roots t pos)).

Lemma view_inside v t pos pin cap : pos+size t<=cap -> pin<cap ->
  Forall (bounded cap) (view_of v t pos pin).
Proof.
  intros B P;unfold view_of;apply pieces_inside;try lia.
  rewrite group_offsets_exact;pose proof (offsets_inside v (layout v t) pos) as R.
  rewrite layout_source,prefix_length in R. eapply Forall_impl; [|exact R]; intuition lia.
Qed.

Lemma piece_text_slice (bank:list nat) pad p : bounded (length bank) p ->
  piece_text bank pad p = read_piece bank p.
Proof.
  destruct p as [s n]; unfold bounded,piece_text;cbn [fst snd]; intro B.
  change (map (fun k=>literal bank pad (s+k)) (seq 0 n) = BlockNames.slice bank s n).
  induction n as [|n IH];[reflexivity|]. rewrite seq_S,map_app.
  replace (S n) with (n+1) by lia. rewrite BlockNames.slice_split, IH by lia.
  rewrite (PRAMNames.slice_one bank pad) by lia; reflexivity.
Qed.

Lemma materialize_words bank pad ps : Forall (bounded (length bank)) ps ->
  materialize (map token_word bank) pad ps = map token_word (flat_map (read_piece bank) ps).
Proof.
  intro H; induction H as [|[s n] ps Bound T IH];[reflexivity|].
  change (piece_text (map token_word bank) pad (s,n) ++ materialize (map token_word bank) pad ps =
          map token_word (read_piece bank (s,n) ++ flat_map (read_piece bank) ps)).
  rewrite map_app,IH,piece_text_slice by now rewrite length_map.
  unfold read_piece; cbn [fst snd]. now rewrite skipn_map,firstn_map.
Qed.

Lemma normalized_view bank pos pin t v tail : pos+size t<=length bank ->
  pin<length bank -> skipn pos bank=prefix t++tail ->
  read_piece bank (pin,1)=prefix marker ->
  materialize (map token_word bank) 0 (view_of v t pos pin) = map token_word (prefix (normalize v t)).
Proof.
  intros B P F M;rewrite materialize_words by (apply view_inside; assumption).
  unfold view_of. now rewrite (@occurrence_pieces_exact v t bank pos pin tail F M).
Qed.

Definition same_views bank j (l r:view) :=
  let vs := [pad_view bank (2^j) l; pad_view bank (2^j) r] in
  (extent l =? extent r) &&
  (root_name bank 0 vs radix_pair_rank j 0 =? root_name bank 0 vs radix_pair_rank j 1).

Lemma same_views_exact bank j l r : extent l<=2^j -> extent r<=2^j ->
  (same_views bank j l r = true <-> materialize bank 0 l = materialize bank 0 r).
Proof.
  intros L R;unfold same_views;rewrite andb_true_iff,!Nat.eqb_eq.
  now apply radix_padded_pair_exact.
Qed.

Definition named_equal v s t :=
  let left := prefix s in let right := prefix t in
  let pin := length left+length right in
  let bank := left++right++prefix marker in
  let l := view_of v s 0 pin in let r := view_of v t (length left) pin in
  same_views (map token_word bank) (Nat.log2_up (Nat.max (extent l) (extent r))) l r.

Lemma word_prefix_inj s t : map token_word (prefix s)=map token_word (prefix t) -> s=t.
Proof.
  intro E;apply prefix_inj;revert E;generalize (prefix s),(prefix t).
  intro xs;induction xs as [|x xs IH]; intros [|y ys] F;try discriminate;auto.
  injection F as X T;apply token_word_inj in X;f_equal;auto.
Qed.

Theorem named_equal_exact v s t : named_equal v s t=true <-> normalize v s = normalize v t.
Proof.
  unfold named_equal.
  set (pin:=length (prefix s)+length (prefix t)).
  set (bank:=prefix s++prefix t++prefix marker).
  set (l:=view_of v s 0 pin). set (r:=view_of v t (length(prefix s)) pin).
  assert (W:Nat.max (extent l) (extent r)<=2^(Nat.log2_up (Nat.max (extent l) (extent r)))).
  { destruct (Nat.max (extent l) (extent r)) as [|x];[cbn;lia|apply Nat.log2_up_le_pow2;lia]. }
  rewrite same_views_exact by lia.
  assert (P:pin<length bank) by (unfold pin,bank;rewrite !length_app;cbn [prefix marker length];lia).
  assert (M:read_piece bank (pin,1)=prefix marker).
  { unfold read_piece,pin,bank;cbn [fst snd].
    rewrite app_assoc,<-length_app,skipn_app,skipn_all,Nat.sub_diag;reflexivity. }
  assert (A:skipn 0 bank = prefix s++(prefix t++prefix marker)) by reflexivity.
  assert (B:skipn (length(prefix s)) bank=prefix t++prefix marker).
  { unfold bank;rewrite skipn_app,skipn_all,Nat.sub_diag;reflexivity. }
  unfold l,r;rewrite (@normalized_view bank 0 pin s v (prefix t++prefix marker)),(@normalized_view bank (length(prefix s)) pin t v (prefix marker));
    try assumption;try (unfold bank;rewrite !length_app,!prefix_length;lia).
  split;[apply word_prefix_inj|congruence].
Qed.

(** This returns a literal verdict from the constructed radix names.
    The absent-hole branch is independent of the supplied argument. *)
Definition indexed_argument b T v :=
  match first 0 b with
  | None => compare_tree (substitute 0 (rank 0) b) T
  | Some _ => if closed_dec 0 v then named_equal v (mark 0 b) (embed T) else false
  end.

Theorem indexed_argument_exact b T v : closed 0 T ->
  (indexed_argument b T v = true <-> substitute 0 v b = T).
Proof.
  intro H;rewrite <-compare_argument_exact by exact H.
  unfold indexed_argument,compare_argument;destruct (first 0 b);[|reflexivity].
  destruct (closed_dec 0 v);[rewrite named_equal_exact,compare_tree_exact|];reflexivity.
Qed.

Print Assumptions named_equal_exact.
Print Assumptions indexed_argument_exact.
