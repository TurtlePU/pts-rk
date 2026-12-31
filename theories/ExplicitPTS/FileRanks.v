From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RAMInput RAMLayout RAMPlacement RAMFileLayout RAMFrameLanes RAMParents RAMAncestors RAMDeclarations
  Paths ClosedTarget CompactViews CompactMachine CompactScope CompactRecords RecordRequests RecordDecision FileDecision FileBindings
  ParallelJudgments ParallelRanks RankLayout RankSegments IndexedRanks PhysicalHeads HeadInputs.
Import ListNotations.

Definition computed xs D h:=sorted_answer xs (rank_before xs D) h.
Theorem proof_rank xs D a h g G c p env L : length xs<=2^h ->framed_region xs ->reads_raw xs a ->reads_proofs xs a ->
  holds_global xs D g G ->(forall j,local_type D j=local_pointer xs j) ->
  placed xs p (proof_node c) ->slots xs p env ->sources xs env L ->bank_agrees a env L ->
  scoped_code g (length env) c=true ->computed xs D h p=read_rank xs D a p.
Proof.
  intros N F R E Glob Loc X S U A V;pose proof (proof_environment _ _ _ _ F E Loc c p env L X V S A) as Env.
  pose proof (rank_input _ _ _ _ _ F R E Glob c p _ L Env V X) as Old.
  pose proof (physical_events _ _ _ _ F Glob c p env L X S U V) as New.
  pose proof (located_end _ _ _ X) as End;pose proof (located_size _ _ _ X) as Inside;pose proof (nonempty_size (proof_node c)).
  unfold computed,sorted_answer;rewrite queried_range by lia.
  change (finish (summarize (main xs (rank_before xs D) p::after xs (rank_before xs D) (owner xs p) (Datatypes.S p) (ends xs p-Datatypes.S p)))=read_rank xs D a p).
  unfold core in New;replace (ends xs p-Datatypes.S p) with (nodes (proof_node c)-1) by lia.
  unfold main;rewrite New,finished_rank;unfold read_rank;rewrite Old,root_rank;destruct (rank_value _);cbn [ranked];now rewrite ?Nat.add_0_r.
Qed.
