From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.PTS Require Import -(notations) Syntax.
From PTSrk.ExplicitPTS Require Import Paths Projection ClosedTarget Intervals Streaming BlockNames
  PRAMScan PRAMNames PRAMProgram PRAMTables PRAMClosed PRAMViews PRAMClassifier
  PRAMInline PRAMInlineProgram PRAMMarks PRAMMarkIndex.
Import ListNotations.

Lemma nth_node t p : nth_error (nodes t) p=subtree t p.
Proof.
  pose proof (nodes_at t p) as P; destruct (subtree t p) as [v|].
  - destruct P as (pre & post & E & L); rewrite E, <- L; rewrite nth_error_app2 by lia; rewrite Nat.sub_diag.
    destruct v; reflexivity.
  - now apply nth_error_None.
Qed.

Lemma nested_subtree s p u q v : subtree s p=Some u -> subtree u q=Some v ->
  subtree s (p+q)=Some v.
Proof.
  intros P Q; pose proof (nodes_at s p) as E; rewrite P in E; destruct E as (pre&post&E&L).
  rewrite <- nth_node,E,<- L; rewrite nth_error_app2 by lia.
  replace (length pre+q-length pre) with q by lia; rewrite nth_error_app1, nth_node;
    [assumption|rewrite nodes_length; eapply subtree_bound; eassumption].
Qed.

Lemma root_subtree v : subtree v 0=Some v.
Proof. destruct v; reflexivity. Qed.

Lemma operand_offsets s p a b v : subtree s p=Some (redex a b v) ->
  subtree s (p+2+size a)=Some b /\ subtree s (p+2+size a+size b)=Some v.
Proof.
  intros R; replace (p+2+size a) with (p+(S (S (size a)))) by lia;
    replace (p+ S(S(size a))+size b) with (p+S (S (size a+size b))) by lia.
  split; eapply nested_subtree; [exact R| |exact R|].
  - cbn [redex subtree size]; rewrite (proj2 (Nat.ltb_lt (S (size a)) (S (size a+size b))) ltac:(destruct b; simpl; lia)).
    rewrite Nat.ltb_irrefl,Nat.sub_diag; apply root_subtree.
  - cbn [redex subtree size]; rewrite Nat.ltb_irrefl,Nat.sub_diag; apply root_subtree.
Qed.

Definition local_cell root (entry : cell) := (fst entry,snd entry-root).
Lemma relative_depths t base k :
  map (local_cell base) (annotated (base+k) t)=annotate k t.
Proof.
  revert k; induction t; intro k0; cbn [annotated annotate map]; unfold local_cell at 1; cbn [fst snd];
    replace (base+k0-base) with k0 by lia; try reflexivity.
  rewrite map_app,IHt1; replace (under o (base+k0)) with (base+under o k0) by (destruct o; simpl; lia).
  rewrite IHt2; f_equal; f_equal; lia.
Qed.

Definition local_interval (rows : list cell) pos count :=
  map (local_cell (nth pos (map snd rows) 0)) (slice rows pos count).

Lemma operand_view t d p v : subtree t p=Some v ->
  local_interval (annotated d t) p (size v)=annotate 0 v.
Proof.
  intro Q; pose proof (subtree_arrays t d p) as A; rewrite Q in A.
  destruct A as (pre&post&k&E&L&S); unfold local_interval; rewrite E, <- L.
  rewrite <- (annotated_size v k),offset_slice,!map_app.
  assert (P : nth (length pre) (map snd pre++map snd (annotated k v)++map snd post) 0=k).
  { rewrite <- (length_map snd pre) at 1; replace (length (map snd pre)) with (length (map snd pre)+0) at 1 by lia.
    rewrite PRAMClosed.interval_read by (rewrite length_map,annotated_size; destruct v; simpl; lia).
    destruct v; reflexivity. }
  rewrite P; rewrite <- (Nat.add_0_r k) at 2; apply relative_depths.
Qed.

Definition mark_check w text src dst n m rows tags lens pos :=
  match indexed_mark tags lens pos with
  | None=>false
  | Some a =>
    let tail:=n-(pos+redex_length a) in
    let mid:=m-(pos+tail) in
    (pos+tail<=?m) &&
    same_range w text src dst pos &&
    generated_eq (local_interval rows (arg_begin a) (arg_size a))
                 (local_interval rows (body_begin a) (body_size a))
                 (slice text (dst+pos) mid) &&
    same_range w text (src+(pos+redex_length a)) (dst+(pos+mid)) tail
  end.

Lemma front_cmp w text src dst n m pos :
  PRAMNames.fits w text -> src+n<=length text -> dst+m<=length text ->
  pos<=n -> pos<=m ->
  same_range w text src dst pos=
  equal_tokens (firstn pos (slice text src n)) (firstn pos (slice text dst m)).
Proof.
  intros; apply Bool.eq_true_iff_eq; rewrite equal_tokens_spec,same_range_spec by (assumption || lia).
  unfold slice; now rewrite !firstn_firstn, !Nat.min_l by lia.
Qed.

Lemma tail_cmp w text src dst n m a b tail :
  PRAMNames.fits w text -> src+n<=length text -> dst+m<=length text ->
  a+tail=n -> b+tail=m ->
  same_range w text (src+a) (dst+b) tail =
  equal_tokens (skipn a (slice text src n)) (skipn b (slice text dst m)).
Proof.
  intros; apply Bool.eq_true_iff_eq; rewrite equal_tokens_spec,same_range_spec by (assumption || lia).
  replace (slice text (src+a) tail) with (slice (slice text src n) a tail) by (apply nested_slice; lia).
  replace (slice text (dst+b) tail) with (slice (slice text dst m) b tail) by (apply nested_slice; lia).
  assert (X : length (slice text src n)-a=tail) by (rewrite exact_length by lia; lia).
  assert (Y : length (slice text dst m)-b=tail) by (rewrite exact_length by lia; lia).
  rewrite <- X at 1; rewrite entire_suffix; rewrite <- Y at 1; now rewrite entire_suffix.
Qed.

Theorem indexed_arrow w text src dst d s t pos :
  PRAMNames.fits w text -> src+size s<=length text -> dst+size t<=length text ->
  slice text src (size s)=Intervals.prefix s -> slice text dst (size t)=Intervals.prefix t ->
  mark_check w text src dst (size s) (size t) (annotated d s) (kinds s) (lengths s) pos=
  check_mark s pos t.
Proof.
  intros F SB TB S T; unfold mark_check,check_mark; rewrite indexed_mark_exact.
  destruct (subtree s pos) as [[r|g|idx|o a v]|] eqn:Q; try reflexivity; destruct o; try reflexivity.
  destruct a as [r|g|idx|o a b]; try reflexivity; destruct o; try reflexivity.
  destruct (operand_offsets _ _ _ _ _ Q) as [Body Arg].
  cbn [arg_begin arg_size body_begin body_size redex_length]; rewrite (operand_view _ _ _ _ Arg),
    (operand_view _ _ _ _ Body).
  unfold splice_test; rewrite !prefix_length; set (rest:=size s-(pos+size (redex a b v))).
  set (mid:=size t-(pos+rest)).
  assert (Old : pos+size (redex a b v)<=size s).
  { pose proof (nodes_at s pos) as A; rewrite Q in A; destruct A as (pre&post&E&L).
    apply (f_equal (@length _)) in E; rewrite !length_app,!nodes_length in E; change (size s=length pre+(size (redex a b v)+length post)) in E; lia. }
  destruct (Nat.leb_spec (pos+rest) (size t)) as [B|B]; cbn [andb]; [|reflexivity].
  rewrite (front_cmp _ _ src dst (size s) (size t) pos F SB TB ltac:(lia) ltac:(lia)).
  rewrite (tail_cmp _ _ src dst (size s) (size t) (pos+size (redex a b v)) (pos+mid) rest F SB TB)
    by (unfold mid,rest in *; lia).
  rewrite <- (nested_slice text dst (size t) pos mid) by (unfold mid; lia).
  now rewrite S,T.
Qed.

Corollary indexed_marked_step {n} w text src dst d (s t:Term nat n) pos :
  PRAMNames.fits w text -> src+tokens s<=length text -> dst+tokens t<=length text ->
  slice text src (tokens s)=Intervals.prefix (prefix_tree s) ->
  slice text dst (tokens t)=Intervals.prefix (prefix_tree t) ->
  (mark_check w text src dst (tokens s) (tokens t) (annotated d (prefix_tree s))
    (kinds (prefix_tree s)) (lengths (prefix_tree s)) pos=true <-> marked pos s t).
Proof. rewrite <- !prefix_size; intros; rewrite indexed_arrow by assumption; apply parallel_mark. Qed.
