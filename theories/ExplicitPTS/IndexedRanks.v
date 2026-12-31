From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RAMFrameLanes RAMPlacement CompactRecords ParallelJudgments ParallelRanks
  RankLayout RecordRequests RecordDecision SortingNetwork GroupedRanges RankSegments.
Import ListNotations.

Definition main xs T i:=if is_product xs i then down else number (T i).
Definition events_at xs T i:=(if closer xs i then [up] else [])++[main xs T i].
Definition slot xs T i:=if closer xs i then join (single up) (single (main xs T i)) else single (main xs T i).
Lemma slot_exact xs T i : slot xs T i=summarize (events_at xs T i).
Proof. unfold slot,events_at;destruct (closer xs i);cbn [app summarize fold_right];now rewrite neutral_r. Qed.
Lemma listed xs T g js : flat_map (add_slot xs T g) js=flat_map (events_at xs T) (filter (fun j=>owner xs j=?g) js).
Proof. induction js;cbn [flat_map filter];[reflexivity|];unfold add_slot at 1;destruct (owner xs a =?g);cbn [flat_map app];now rewrite IHjs. Qed.
Lemma sum_slots xs T js : product (map (slot xs T) js)=summarize (flat_map (events_at xs T) js).
Proof. induction js;[reflexivity|];change (join (slot xs T a) (product (map (slot xs T) js))=summarize (events_at xs T a++flat_map (events_at xs T) js));
  now rewrite IHjs,slot_exact,summary_append. Qed.

Definition slot_bank xs T h := fun j=>slot xs T (read (order h (owner xs)) j).
Definition sorted_answer xs T h p :=
  let g:=owner xs p in let n:=2^h in
  let l:=bound h (owner xs) (g*n+S p) in let r:=bound h (owner xs) (g*n+ends xs p) in
  finish (join (single (main xs T p)) (query (slot_bank xs T h) (S h) l (r-l))).
Lemma queried_range xs T h g lo hi : lo<=hi<=2^h ->
  let l:=bound h (owner xs) (g*2^h+lo) in let r:=bound h (owner xs) (g*2^h+hi) in
  query (slot_bank xs T h) (S h) l (r-l)=summarize (after xs T g lo (hi-lo)).
Proof.
  intros W l r;pose proof (bound_spec h (owner xs) (g*2^h+hi)) as [B _];fold r in B.
  rewrite query_exact by (rewrite Nat.pow_succ_r';pose proof (Nat.pow_nonzero 2 h);lia).
  change (product (map (fun i=>slot xs T (read (order h (owner xs)) i)) (seq l (r-l)))=summarize (after xs T g lo (hi-lo))).
  rewrite <- (map_map (read (order h (owner xs))) (slot xs T));change (product (map (slot xs T) (addresses h (owner xs) g lo hi))=summarize (after xs T g lo (hi-lo))).
  rewrite grouped_range by auto;rewrite sum_slots;unfold after;now rewrite listed.
Qed.
Theorem indexed_component xs D a h p : S p<=ends xs p<=2^h ->
  sorted_answer xs (boundary_rank xs D a) h p=finish (summarize (records_rank xs D a p)).
Proof.
  intro W;unfold sorted_answer;rewrite (queried_range _ _ _ _ _ _ W).
  unfold records_rank,core,main;simpl summarize;replace (ends xs p-p-1) with (ends xs p-S p) by lia;reflexivity.
Qed.
Theorem physical_rank xs D a h p : S p<=ends xs p<=2^h ->
  forall q,records_rank xs D a p=events q ->
  sorted_answer xs (boundary_rank xs D a) h p=read_rank xs D a p.
Proof.
  intros W q E;rewrite indexed_component by auto;unfold read_rank;rewrite E,finished_rank,root_rank.
  destruct (rank_value q);cbn [ranked];now rewrite ?Nat.add_0_r.
Qed.
