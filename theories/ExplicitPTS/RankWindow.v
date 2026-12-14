From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RAMFrameLanes RecordRequests RecordDecision ParallelJudgments ParallelRanks
  SortingNetwork GroupedRanges IndexedRanks FileRanks RankLayout PhysicalHeads RankSegments RankBlocks RankQueries RankPorts RankPipeline RankCost RankComputed
  PRAMProgram PRAMState.
Import ListNotations.

(** A physical bank may contain arbitrary rows beyond the last record.
    Both binary searches delimit precisely the component inside this
    subtree, including when its end falls on the padding boundary. *)
Lemma queried_words h groups slots g lo hi : lo<=hi<=2^h ->
  let l:=bound h groups (g*2^h+lo) in let r:=bound h groups (g*2^h+hi) in
  query (sorted_slots h groups slots) (S h) l (r-l)=
  product (map slots (filter (fun j=>groups j=?g) (seq lo (hi-lo)))).
Proof.
  intros W l r;pose proof (bound_spec h groups (g*2^h+hi)) as [B _];fold r in B.
  rewrite query_exact by (rewrite Nat.pow_succ_r';pose proof (Nat.pow_nonzero 2 h);lia).
  rewrite <-(grouped_range h groups g lo hi W);unfold addresses;fold l r;rewrite map_map.
  f_equal;apply map_ext_in;intros j J;apply in_seq in J;unfold sorted_slots.
  pose proof (ordered_bounds h groups (g*2^h+lo) (g*2^h+hi) ltac:(lia));fold l r in H.
  now rewrite (proj2 (Nat.ltb_lt j (2^h)) ltac:(lia)).
Qed.
Lemma subtree_result xs D h grp stop a b p :
  S p<=ends xs p<=length xs ->length xs<=2^h ->
  (forall j,j<length xs->grp j=owner xs j) ->stop p=ends xs p ->
  a p=single (main xs (rank_before xs D) p) ->
  (forall j,j<length xs-> b j=slot xs (rank_before xs D) j) ->
  state_result h grp stop a b p=optional_word (computed xs D h p).
Proof.
  intros W N G E A B;unfold state_result,start_state,done,range_start,range_end,upper,computed,sorted_answer,rank_word.
  cbn [position remaining answer];rewrite E,Nat.min_r,Nat.max_r,A by lia.
  rewrite queried_words,queried_range by lia.
  set (T:=rank_before xs D);rewrite (G p) by lia;unfold after;rewrite listed,<-sum_slots.
  assert (F:filter (fun j=>grp j=?owner xs p) (seq (S p) (ends xs p-S p))=
            filter (fun j=>owner xs j=?owner xs p) (seq (S p) (ends xs p-S p))).
  { apply filter_ext_in;intros j J;apply in_seq in J;now rewrite G by lia. }
  rewrite F;set (js:=filter _ _);assert (H:map b js=map (slot xs T) js).
  { apply map_ext_in;intros j J;unfold js in J;apply filter_In in J as [J _];apply in_seq in J;apply B;lia. }
  rewrite H;destruct (finish _);reflexivity.
Qed.
Theorem padded_rank_program xs D h m a b :
  let n:=2^h in length xs<=n ->
  (forall j,j<n->m 0 j<n) -> (forall j,j<length xs->m 0 j=owner xs j) ->
  (forall j,j<length xs->m 1 j=ends xs j) ->
  (forall j,j<length xs->a j=single (main xs (rank_before xs D) j)) ->
  (forall j,j<length xs->b j=slot xs (rank_before xs D) j) ->
  (forall i,i<4*n->m 2 i=word a i) -> (forall i,i<4*n->m 3 i=word b i) ->
  let cs:=schedule h in (forall j,S j<=ends xs j<=length xs ->run cs m 7 j=optional_word (computed xs D h j)) /\
  Forall legal_stage (history cs m) /\work (history cs m)<=8*n*rate h /\span (history cs m)<=rate h.
Proof.
  intros n N Range G E A B MA MB cs;destruct (rank_execution h (m 0) (m 1) a b m Range
    (fun _ _=>eq_refl) (fun _ _=>eq_refl) MA MB) as [V L];split.
  - intros j J;rewrite V by (fold n;lia);apply subtree_result;auto;[apply E|apply A];lia.
  - split;[exact L|apply pipeline_cost].
Qed.
