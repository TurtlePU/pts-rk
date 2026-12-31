From Stdlib Require Import Arith.PeanoNat Lists.List Sorting.Permutation Sorting.Sorted Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetVector NetNumerals RAMPortGraph RAMPortTrace
  ClosedTarget Intervals PairSchedule BlockNames.
From PTSrk.ExplicitPTS.research Require Import AdaptiveMarker OccurrenceViews RadixPartition
  RadixOrder RadixInteraction RadixPorts RadixPortSort.
Import ListNotations.
Set Implicit Arguments.

(** Every directory row names a complete prefix-tree interval in the same
    shared text. Query intervals may occur outside this particular operand. *)
Definition placed (text:list token) (t:ClosedTarget.tree) p :=
  exists tail, skipn p text = Intervals.prefix t ++ tail.

Lemma placed_bounds text t p : placed text t p ->
  p+ClosedTarget.size t<=length text /\ BlockNames.slice text p (ClosedTarget.size t)=Intervals.prefix t.
Proof.
  intros [tail E];pose proof (f_equal (@length token) E) as V.
  rewrite length_skipn,length_app,prefix_length in V.
  assert (0<ClosedTarget.size t) by (destruct t;cbn;lia).
  split;[lia|]. unfold BlockNames.slice;rewrite E,<-prefix_length;apply take_prefix.
Qed.

Lemma directory_placed text t : forall p, placed text t p ->
  Forall (fun e => placed text (fst e) (snd e)) (roots t p).
Proof.
  induction t as [r|s|k|o l L r R];intros p E;cbn [roots];constructor;auto.
  apply Forall_app;split;[apply L|apply R];destruct E as [tail E];cbn [Intervals.prefix] in E.
  - exists (Intervals.prefix r++tail).
    replace (S p) with (1+p) by lia;rewrite <-skipn_skipn,E;cbn;now rewrite app_assoc.
  - exists tail. replace (S p+ClosedTarget.size l) with (ClosedTarget.size l+1+p) by lia.
    rewrite <-skipn_skipn,E. replace (ClosedTarget.size l+1) with (S (ClosedTarget.size l)) by lia.
    cbn [skipn List.app];rewrite <-app_assoc,<-prefix_length,skipn_app,skipn_all,Nat.sub_diag;reflexivity.
Qed.

Definition cell text h p := nth p (BlockNames.table text h) 0.
Lemma cell_at text h p : p<length text ->
  nth_error (BlockNames.table text h) p=Some(cell text h p).
Proof.
  intro P;apply nth_error_nth'. unfold BlockNames.table;now rewrite !length_map,length_seq.
Qed.
Lemma cell_bound text h p : p<length text -> cell text h p<=length text.
Proof.
  intro P;pose proof (read_table text h p P) as H;rewrite cell_at in H by exact P;
  injection H as H;rewrite H;etransitivity;[apply name_bounded|];
  now rewrite length_map,length_seq.
Qed.

Definition word_width (text:list token) := Nat.log2_up (S (length text)).
Definition head_name text p n := cell text (Nat.log2 n) p.
Definition tail_name text p n := cell text (Nat.log2 n) (p+(n-2^Nat.log2 n)).
Definition three w a b c := digits w a ++ digits w b ++ digits w c.
Definition interval_key text p len :=
  three (word_width text) len (head_name text p len) (tail_name text p len).

Lemma three_length w a b c : length(three w a b c)=3*w.
Proof. unfold three;rewrite !length_app,!digits_length;lia. Qed.

Lemma three_equal w a b c x y z :
  a<2^w -> b<2^w -> c<2^w -> x<2^w -> y<2^w -> z<2^w ->
  (number(three w a b c)=number(three w x y z) <-> a=x /\ b=y /\ c=z).
Proof.
  intros A B C X Y Z;split;[|intros [-> [-> ->]];reflexivity].
  intro H;apply binary_injective in H;[|now rewrite !three_length].
  unfold three in H;apply split_equal in H as [F G];[|now rewrite !digits_length].
  apply split_equal in G as [M N];[|now rewrite !digits_length].
  apply (f_equal number) in F,M,N;rewrite !digits_number in F,M,N by assumption;auto.
Qed.

Lemma valid_fields text t p : placed text t p ->
  let len:=ClosedTarget.size t in let w:=word_width text in
  len < 2^w /\ head_name text p len < 2^w /\ tail_name text p len < 2^w.
Proof.
  intros P len w;pose proof (placed_bounds P) as [Cap _].
  assert (0<len) by (unfold len;destruct t;cbn;lia).
  assert (W:S(length text)<=2^w) by (unfold w,word_width;apply Nat.log2_up_le_pow2;lia).
  assert (Pow:0<2^Nat.log2 len) by (pose proof (Nat.pow_nonzero 2 (Nat.log2 len) ltac:(lia));lia).
  fold len in Cap. unfold head_name,tail_name.
  pose proof (@cell_bound text (Nat.log2 len) p ltac:(lia)).
  pose proof (@cell_bound text (Nat.log2 len) (p+(len-2^Nat.log2 len)) ltac:(lia));lia.
Qed.

Theorem interval_key_exact text x y p q : placed text x p -> placed text y q ->
  (number(interval_key text p (ClosedTarget.size x))=number(interval_key text q (ClosedTarget.size y)) <-> x=y).
Proof.
  intros X Y;pose proof (valid_fields X) as [A [B C]];pose proof (valid_fields Y) as [D [E F]].
  pose proof (placed_bounds X) as [I U];pose proof (placed_bounds Y) as [J V].
  unfold interval_key;rewrite three_equal by assumption.
  assert (Pos:0<ClosedTarget.size x) by (destruct x;cbn;lia).
  assert (Pow:0<2^Nat.log2 (ClosedTarget.size x)) by
    (pose proof (Nat.pow_nonzero 2 (Nat.log2 (ClosedTarget.size x)) ltac:(lia));lia).
  split.
  - intros [Len [H T]]. rewrite <-Len in J,V,H,T.
    apply prefix_inj;rewrite <-U,<-V;apply (proj1 (two_blocks_exact text p q _ Pos I J)).
    unfold two_blocks;rewrite !cell_at by lia;unfold head_name,tail_name in H,T;congruence || intuition congruence.
  - intros ->;split;[reflexivity|].
    assert (K:two_blocks text p q (ClosedTarget.size y)).
    { apply (proj2 (two_blocks_exact text p q _ Pos I J));congruence. }
    unfold two_blocks in K;rewrite !cell_at in K by lia.
    unfold head_name,tail_name;intuition congruence.
Qed.

(** The payload keeps both the grouping key and the original offset.
    The sort's private cursor consumes a separate copy of the key. *)
Definition payload text (e:ClosedTarget.tree*nat) :=
  interval_key text (snd e) (ClosedTarget.size (fst e)) ++ digits (word_width text) (snd e).
Definition key_part (text:list token) (bs:list bool) := firstn (3*word_width text) bs.
Definition address_part (text:list token) (bs:list bool) := number (skipn (3*word_width text) bs).
Lemma payload_key text e : key_part text (payload text e) =
  interval_key text (snd e) (ClosedTarget.size (fst e)).
Proof.
  unfold key_part,payload;rewrite <- (three_length (word_width text) (ClosedTarget.size (fst e))
      (head_name text (snd e) (ClosedTarget.size (fst e))) (tail_name text (snd e) (ClosedTarget.size (fst e)))).
  apply take_prefix.
Qed.
Lemma payload_address text e : placed text (fst e) (snd e) -> address_part text (payload text e)=snd e.
Proof.
  intro P;pose proof (placed_bounds P) as [B _].
  assert (W:S(length text)<=2^word_width text) by (unfold word_width;apply Nat.log2_up_le_pow2;lia).
  unfold address_part,payload;rewrite <- (three_length (word_width text) (ClosedTarget.size (fst e))
      (head_name text (snd e) (ClosedTarget.size (fst e))) (tail_name text (snd e) (ClosedTarget.size (fst e)))).
  unfold interval_key;rewrite skipn_app,skipn_all,Nat.sub_diag;apply digits_number;lia.
Qed.

Definition hits_for text p v (bs:list bool) :=
  value (key_part text) bs =? number (interval_key text p (ClosedTarget.size (embed v))).

Lemma input_hits text target v es :
  placed text (embed v) target ->
  Forall (fun e=>placed text (fst e) (snd e)) es ->
  map (address_part text) (filter (hits_for text target v) (map (payload text) es))=matches v es.
Proof.
  intros T;induction 1 as [|e es P All IH];[reflexivity|].
  unfold matches in *;cbn [filter map];unfold hits_for at 1;unfold value;rewrite payload_key.
  pose proof (interval_key_exact P T) as E.
  destruct (compare_tree (fst e) (embed v)) eqn:C.
  - apply compare_tree_exact in C. rewrite (proj2 (Nat.eqb_eq _ _) (proj2 E C));cbn [map];rewrite payload_address by assumption;now rewrite IH.
  - assert (N:fst e<>embed v) by (intro H;apply compare_tree_exact in H;congruence).
    rewrite (proj2 (Nat.eqb_neq _ _) ltac:(intros H;apply N,E,H));exact IH.
Qed.

(** Each equal-key run in the output graph contains exactly the requested
    preorder addresses, in order, even when the value has no occurrence. *)
Theorem physical_occurrence_groups text t pos (input:RadixInteraction.bank bytes) :
  placed text t pos ->
  let xs:=map (payload text) (roots t pos) in let width:=3*word_width text in
  opt_contents input=map (RadixOrder.pending (key_part text) 0) xs ->
  forall (A:Set) (i:A), exists out d work,
    RAMPortTrace.path RadixPorts.positive RadixPorts.table
      (diagram (Loop width input) (var i)) d work (diagram (Answer out) (var i)) /\
    d<=1+width*(3*(opt_height input+width)+4) /\
    work<=1+width*(5*ClosedTarget.size t+3) /\
    let ys:=map (@snd (list bool) bytes) (opt_contents out) in
    StronglySorted Nat.le (map (value (key_part text)) ys) /\
    forall v target, placed text (embed v) target ->
      map (address_part text) (filter (hits_for text target v) ys)=matches v (roots t pos).
Proof.
  intros T xs w C A i.
  assert (Lengths:Forall (fun a=>length(key_part text a)<=w) xs).
  { apply Forall_forall;intros a _;unfold key_part,w;rewrite length_firstn;lia. }
  destruct (@verified_sort (key_part text) w input xs C Lengths A i) as [out [d [work [Run [Time [Charge [Perm [Ord Stable]]]]]]]].
  exists out,d,work;split;[exact Run|];split;[exact Time|].
  assert (L:opt_leaves input=ClosedTarget.size t).
  { rewrite <-opt_length,C,length_map;unfold xs;rewrite length_map;apply roots_count. }
  split;[lia|];split;[exact Ord|]. intros v target V;unfold hits_for;rewrite Stable.
  apply input_hits;[exact V|now apply directory_placed].
Qed.
(** A concrete initial diagram takes the low-height ordered layout of the
    precomputed directory rows. Empty subtrees are pruned. *)
Fixpoint pack_rows {A:Type} h (xs:list A) : option (rope A) :=
  match h with
  | 0 => match xs with []=>None | x::_ => Some(Leaf x) end
  | S k => match xs with []=>None | _ =>
    append (pack_rows k (firstn (2^k) xs)) (pack_rows k (skipn (2^k) xs)) end
  end.

Lemma pack_rows_contents {A} h : forall (xs:list A), length xs<=2^h ->
  opt_contents (pack_rows h xs)=xs.
Proof.
  induction h as [|h IH];intros xs H;destruct xs as [|x xs];try reflexivity.
  - destruct xs;[reflexivity|cbn in H;lia].
  - set (ys:=x::xs) in *. change (opt_contents (append (pack_rows h (firstn (2^h) ys))
       (pack_rows h (skipn (2^h) ys)))=ys).
    rewrite append_contents,!IH;[apply firstn_skipn|rewrite length_skipn,Nat.pow_succ_r' in *;lia|
      rewrite length_firstn;lia].
Qed.

(** Attach one private bit cursor to each payload on a balanced tree,
    then consume those cursors by stable partitions. *)
Definition cursor_sort {A} (key:A->list bool) w (xs:list A) :=
  let keys:=map (RadixOrder.pending key 0) xs in
  let input:=pack_rows (Nat.log2_up (S(length xs))) keys in
  map (@snd (list bool) A)
    (opt_contents (Nat.iter w (pass_map (@pop_bit A)) input)).
Lemma cursor_sort_exact {A} (key:A->list bool) w xs :
  cursor_sort key w xs=sorted_values key w xs.
Proof.
  unfold cursor_sort;rewrite (@cursor_sort_contents A key w _ xs).
  - rewrite map_map;apply map_id.
  - apply pack_rows_contents;rewrite length_map.
    eapply Nat.le_trans;[apply Nat.le_succ_diag_r|apply Nat.log2_up_le_pow2;lia].
Qed.

Lemma pack_rows_height {A} h : forall (xs:list A), opt_height (pack_rows h xs)<=h.
Proof.
  induction h as [|h IH];intros [|x xs];try (cbn;lia).
  set (ys:=x::xs).
  change (opt_height (append (pack_rows h (firstn (2^h) ys))
     (pack_rows h (skipn (2^h) ys)))<=S h).
  pose proof (IH (firstn (2^h) ys)) as L;pose proof (IH (skipn (2^h) ys)) as R.
  destruct (pack_rows h (firstn (2^h) ys)), (pack_rows h (skipn (2^h) ys));
    cbn [opt_height append RadixPartition.height] in *;lia.
Qed.

Definition initial text t pos :=
  pack_rows (Nat.log2_up (ClosedTarget.size t))
    (map (RadixOrder.pending (key_part text) 0) (map (payload text) (roots t pos))).

Corollary prepared_occurrence_groups text t pos : placed text t pos ->
  forall (A:Set) (i:A), let width:=3*word_width text in exists out d work,
    RAMPortTrace.path RadixPorts.positive RadixPorts.table
      (diagram (Loop width (initial text t pos)) (var i)) d work (diagram (Answer out) (var i)) /\
    d<=1+width*(3*(Nat.log2_up (ClosedTarget.size t)+width)+4) /\
    work<=1+width*(5*ClosedTarget.size t+3) /\
    let ys:=map (@snd (list bool) bytes) (opt_contents out) in
    StronglySorted Nat.le (map (value (key_part text)) ys) /\
    forall v target, placed text (embed v) target ->
      map (address_part text) (filter (hits_for text target v) ys)=matches v (roots t pos).
Proof.
  intros T A i width.
  assert (C:opt_contents(initial text t pos) =
      map (RadixOrder.pending (key_part text) 0) (map (payload text) (roots t pos))).
  { unfold initial;apply pack_rows_contents;rewrite !length_map,roots_count.
    apply Nat.log2_up_le_pow2;[destruct t;cbn;lia|lia]. }
  destruct (@physical_occurrence_groups text t pos _ T C A i) as [out [d [v [Go [D More]]]]].
  exists out,d,v;split;[exact Go|];split;[|exact More]. fold width in D.
  eapply Nat.le_trans;[exact D|]. apply Nat.add_le_mono_l,Nat.mul_le_mono_l,Nat.add_le_mono_r,
    Nat.mul_le_mono_l,Nat.add_le_mono_r,pack_rows_height.
Qed.

Print Assumptions interval_key_exact.
Print Assumptions physical_occurrence_groups.
Print Assumptions prepared_occurrence_groups.
