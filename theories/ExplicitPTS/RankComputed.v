From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RAMFrameLanes RecordRequests RecordDecision ParallelJudgments ParallelRanks
  GroupedRanges IndexedRanks FileRanks RankLayout PhysicalHeads RankSegments RankBlocks RankQueries RankPorts RankPipeline RankCost
  PRAMProgram PRAMState.
Import ListNotations.
Definition optional_word v:=match v with None=>0|Some k=>S k end.
Lemma result_agrees xs D h p :let n:=2^h in S p<=ends xs p<=n ->
  state_result h (owner xs) (ends xs) (fun j=>single (main xs (rank_before xs D) j)) (slot xs (rank_before xs D)) p=
  optional_word (computed xs D h p).
Proof.
  intros n W;unfold state_result,start_state,done,computed,sorted_answer,range_start,range_end,rank_word,upper.
  cbn [position remaining answer];fold n;rewrite Nat.min_r,Nat.max_r by lia.
  set (T:=rank_before xs D);set (g:=owner xs);set (l:=bound h g (g p*n+S p));set (r:=bound h g (g p*n+ends xs p)).
  assert (B:r<=n) by (pose proof (bound_spec h g (g p*n+ends xs p)) as [Z _];fold n r in Z;lia).
  assert (V:r-l<2^(S h)) by (rewrite Nat.pow_succ_r';fold n;pose proof (Nat.pow_nonzero 2 h);unfold n in *;lia).
  rewrite !query_exact by exact V.
  assert (Q:map (sorted_slots h g (slot xs T)) (seq l (r-l))=map (slot_bank xs T h) (seq l (r-l))).
  { apply map_ext_in;intros j J;apply in_seq in J;assert (R:l<=r) by (unfold l,r;apply ordered_bounds;lia).
    unfold sorted_slots;rewrite (proj2 (Nat.ltb_lt j (2^h)) ltac:(fold n;lia));reflexivity. }
  rewrite Q;destruct (finish _);reflexivity.
Qed.
Theorem computed_rank_program xs D h m :let n:=2^h in let T:=rank_before xs D in
  (forall j,j<n ->m 0 j=owner xs j) ->(forall j,j<n ->m 1 j=ends xs j) ->
  (forall i,i<4*n ->m 2 i=word (fun j=>single (main xs T j)) i) ->(forall i,i<4*n ->m 3 i=word (slot xs T) i) ->
  let cs:=schedule h in (forall j,S j<=ends xs j<=n ->run cs m 7 j=optional_word (computed xs D h j)) /\
  Forall legal_stage (history cs m) /\work (history cs m)<=8*n*rate h /\span (history cs m)<=rate h.
Proof.
  intros n T G E A B cs;destruct (rank_execution h (owner xs) (ends xs) (fun j=>single (main xs T j)) (slot xs T) m
    ltac:(intros j J;pose proof (owner_le xs j);lia) G E A B) as [V W];fold cs n in * || idtac.
  split;[intros j J;rewrite V by lia;apply result_agrees,J|split;[exact W|apply pipeline_cost]].
Qed.
