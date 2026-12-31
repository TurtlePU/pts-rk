From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RAMLayout RAMFrameLanes RAMParents RAMScopeFields RAMAncestors RAMFileLayout
  ClosedTarget Intervals FileCosts CompactViews CompactMachine CompactScope CompactRecords RecordRequests RecordCodec
  RAMErasePacking RAMEraseWords RAMEraseStorage RawIntervals OperandArena
  PRAMScan PRAMNames PRAMTables PRAMClassifier PRAMClosed PRAMDispatch.
Import ListNotations.

Definition inputs_fit b xs:=forall i t,tag_at xs i=Some t->argument t<2^b.
Definition cell_ok (b n:nat) (c:token*nat):=token_word (fst c)<2^(4+b) /\snd c<S n.
Lemma rank_bound xs:forall i,i<length xs->current_h xs i<=i.
Proof.
  intro i;induction i as [i IH] using (well_founded_induction Nat.lt_wf_0);intro I;destruct i as [|i];[unfold current_h;rewrite level_zero;lia|].
  pose proof (parent_lt xs (S i) ltac:(lia)) as K;unfold current_h;rewrite level_edge by lia.
  specialize (IH _ K ltac:(lia));unfold current_h in IH.
  assert (W:edge_attr RAMAncestors.binding xs (S i)<=1).
  { unfold edge_attr;cbn [Nat.eqb];destruct (nth_error xs (parents xs (S i))) as [[[t|] stop]|];try lia;destruct (local_weight _ _ _);cbn;lia. }
  lia.
Qed.
Lemma tagged_depth xs i t:tag_at xs i=Some t->current_h xs i< S (length xs).
Proof. intro T;assert (I:i<length xs) by (apply nth_error_Some;unfold tag_at in T;intro E;rewrite E in T;discriminate).
  pose proof (rank_bound _ _ I);lia. Qed.
Lemma token_bound b t:argument t<2^b->
 token_word (RawIntervals.raw_token t)<2^(4+b) /\Forall (fun u=>token_word u<2^(4+b)) (packet t).
Proof. intro B;pose proof (Nat.pow_nonzero 2 b ltac:(lia));rewrite Nat.pow_add_r;change (2^4) with 16.
 destruct t;cbn [argument RawIntervals.raw_token token_word packet] in *. all: split;[cbn;lia|repeat (apply Forall_cons;[cbn;lia|]);apply Forall_nil]. Qed.
Lemma raw_words xs b:inputs_fit b xs->Forall (cell_ok b (length xs)) (raw_cells xs).
Proof.
  intro F;unfold raw_cells;apply Forall_app;split.
  - apply Forall_forall;intros c I;apply in_map_iff in I as [i [<- M]];unfold RawIntervals.cell;destruct (tag_at xs i) as [t|] eqn:T.
    + split;[now apply token_bound,F with (i:=i)|now apply tagged_depth with (t:=t)].
    + split;[apply Nat.neq_0_lt_0,Nat.pow_nonzero;lia|cbn;lia].
  - constructor;[split;[apply Nat.neq_0_lt_0,Nat.pow_nonzero;lia|cbn;lia]|constructor].
Qed.
Lemma erased_words xs b:inputs_fit b xs->Forall (cell_ok b (length xs)) (cells xs).
Proof.
  intro F;assert (D:cell_ok b (length xs) (rank_token 0,0)) by (split;[apply Nat.neq_0_lt_0,Nat.pow_nonzero;lia|cbn;lia]).
  unfold cells;apply Forall_app;split;[|constructor;[exact D|induction (padding xs);constructor;assumption]].
  apply Forall_forall;intros c I;unfold cell_data,blocks in I;apply in_flat_map in I as [i [N C]];unfold RAMErasePacking.fetch in C.
  destruct (tag_at xs (origin xs i)) as [t|] eqn:T;[|contradiction].
  apply in_map_iff in C as [u [<- U]];split;[apply (proj1 (Forall_forall _ _) (proj2 (token_bound b t (F _ _ T))) _ U)|now apply tagged_depth with (t:=t)].
Qed.
Theorem raw_width xs b cat:inputs_fit b xs->width_ok (RAMEraseStorage.arena xs (4+b) (S (length xs)) cat).
Proof.
  intro F;pose proof (proj2 (Forall_app _ _ _) (conj (raw_words _ _ F) (erased_words _ _ F))) as H.
  set (d:=RAMEraseStorage.arena xs (4+b) (S (length xs)) cat).
  change (Forall (cell_ok b (length xs)) (rows d)) in H;unfold width_ok,PRAMNames.fits,text,section_text.
  split;[rewrite map_map,Forall_map|];apply Forall_forall;intros c I;apply (proj1 (Forall_forall _ _) H _ I).
Qed.
Lemma capacity_bound xs:capacity xs<=2*(length xs+1).
Proof.
  unfold capacity,rounds,scan_depth;rewrite Nat.pow_succ_r';destruct (length xs) as [|n];[cbn;lia|].
  pose proof (Nat.log2_spec (S n) ltac:(lia));lia.
Qed.
Lemma blocks_bound xs p n:length (blocks xs (cells_at xs) p n)<=2*n.
Proof.
  revert p;induction n;intro p;[reflexivity|];cbn [blocks seq flat_map];rewrite length_app;specialize (IHn (S p));
    unfold blocks in IHn.
  assert (B:length (RAMErasePacking.fetch xs (cells_at xs) (origin xs p))<=2) by
    (unfold RAMErasePacking.fetch,cells_at;destruct (tag_at xs (origin xs p)) as [t|];[rewrite length_map;destruct t;cbn;lia|cbn;lia]).
  lia. Qed.
Lemma erased_cell_count xs:length (cells xs)=S (2*capacity xs).
Proof. unfold cells,padding;rewrite length_app;cbn [length];rewrite repeat_length;
 unfold cell_data;pose proof (blocks_bound xs 0 (capacity xs));lia. Qed.
Theorem arena_size xs w hi fs:length (text (RAMEraseStorage.arena xs w hi fs))<=8*(length xs+1).
Proof.
  unfold text,section_text;rewrite length_map;cbn [RAMEraseStorage.arena arena_for rows];rewrite length_app,prefix_size,erased_cell_count;pose proof (capacity_bound xs);lia. Qed.
Lemma arena_lower xs w hi fs:length xs<=length (text (RAMEraseStorage.arena xs w hi fs)).
Proof. unfold text,section_text;rewrite length_map;cbn [RAMEraseStorage.arena arena_for rows];rewrite length_app,prefix_size;lia. Qed.
