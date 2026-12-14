From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RAMLayout RAMPlacement RAMFileLayout RAMFrameLanes RAMParents RAMScopeFields RAMAncestors
  ClosedTarget CompactMachine CompactScope CompactRecords RecordRequests RecordContents Intervals BlockNames
  PRAMClassifier PRAMClosed PRAMOperands PRAMDispatch RawIntervals.
Import ListNotations.

(** The ordinary records occupy the first bank region and the retained
    erasures the second. Both physical regions include a default cell. *)
Definition pointer xs erase_offset b:=match b with raw_at p=>raw_address xs p
  | erased_at p=>S (length xs)+erase_offset p | known_rank _=>0 end.
Definition width_at xs erase_size b:=match b with raw_at p=>raw_count xs p
  |erased_at p=>erase_size p|known_rank _=>1 end.
Definition arena_for xs ec es epos elen w high catalog:=Arena
  (raw_cells xs++ec) (raw_sizes xs++es) (pointer xs epos) (width_at xs elen) w high catalog.
Definition data_for xs er:=Arrays (read_raw xs) er (paths (contents_at xs)).
Lemma prefix_size xs : length (raw_cells xs)=S (length xs).
Proof. unfold raw_cells;rewrite length_app,length_map,length_seq;cbn;lia. Qed.
Lemma resident_left l r pos t: resident l pos t ->resident (l++r) pos t.
Proof. intros [d [B H]];exists d;split;[rewrite length_app;lia|]. unfold slice in *;
  rewrite skipn_app,firstn_app,length_skipn;replace (size t-(length l-pos)) with 0 by lia;cbn;now rewrite app_nil_r. Qed.
Lemma resident_right l r pos t: resident r pos t ->resident (l++r) (length l+pos) t.
Proof. intros [d [B H]];exists d;split;[rewrite length_app;lia|]. unfold slice;rewrite skipn_app,skipn_all2 by lia;cbn;
  replace (length l+pos-length l) with pos by lia;exact H. Qed.
Theorem full_storage xs ec es epos elen w high catalog er:
  framed_region xs ->physical_tree xs ->(forall p,resident ec (epos p) (er p) /\ elen p=size (er p)) ->
  let d:=arena_for xs ec es epos elen w high catalog in storage (rows d) (ptr d) (count d) (data_for xs er).
Proof.
  intros F T E d [p|p|k];cbn [d arena_for ptr rows count fetch data_for pointer width_at erased ordinary];auto.
  - destruct (raw_storage _ p F T) as [R B];auto using resident_left.
  - destruct (E p) as [R B];rewrite <- prefix_size;auto using resident_right.
Qed.
Theorem raw_target xs ec es ep el w high catalog p t : framed_region xs ->RAMPlacement.placed xs p (raw_node t) ->
  indexed_target (arena_for xs ec es ep el w high catalog) (raw_at p) t.
Proof.
  intros F X;pose proof (located_size _ _ _ X) as B;rewrite raw_length in B;pose proof (MarkedCursor.tree_positive t) as P.
  pose proof (raw_placement _ F _ _ X) as [C N].
  assert (A:raw_address xs p=p).
  { unfold raw_address;rewrite (known_tag _ _ _ X);destruct (kind_eq _ _);[reflexivity|exfalso;apply n;apply (proj1 (raw_form t))]. }
  set (n:=length xs);set (s:=n-p-size t).
  exists (segment (cell xs) 0 p),(segment (cell xs) (p+size t) s++(rank_token 0,0)::ec),
    (segment (span_at xs) 0 p),(segment (span_at xs) (p+size t) s++1::es),(current_h xs p).
  cbn [arena_for ptr rows count PRAMDispatch.ends width_at pointer];rewrite A;unfold raw_count;
    rewrite A,(proj2 (Nat.eqb_neq p (length xs)) ltac:(lia)).
  split;[unfold segment;now rewrite length_map,length_seq|];split;[unfold span_at;rewrite (located_end _ _ _ X),raw_length;lia|].
  split;[unfold segment;now rewrite !length_map|].
  unfold raw_cells,raw_sizes;rewrite <-!app_assoc;cbn [List.app].
  change (segment (cell xs) 0 n++(rank_token 0,0)::ec=_ /\ segment (span_at xs) 0 n++1::es=_) || idtac.
  pose proof (full_segment (cell xs) n p (size t) ((rank_token 0,0)::ec) B) as U;
    pose proof (full_segment (span_at xs) n p (size t) (1::es) B) as V.
  rewrite C in U;rewrite N in V;auto.
Qed.
