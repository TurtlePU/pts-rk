From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RAMInput RAMCode RAMLayout RAMPlacement RAMFileLayout RAMFrameLanes RAMAncestors RAMDeclarations
 Paths Judgment CompactMachine CompactScope CompactRecords RecordRequests RecordDecision FileDecision FileBindings FieldChecks RankLayout
 TreePlan TreeSpine TreeEncoding TreeRankInputs FileRankDriver ParallelJudgments PRAMScan PRAMFleet RequestLayout.
Import ListNotations.

Definition bit (evaluate:demand->bool) r:=match r with Some d=>evaluate d|None=>true end.
Definition accepts xs k d h b sp evaluate:=forall i,i<lanes d (length xs)->bit evaluate (row d xs k h b sp i)=true.
Lemma dense xs k evaluate lo hi:lo<=hi->
 (forall i,4*lo<=i<4*hi->bit evaluate (ordinary xs k i)=true)<->
 forallb (fun p=>forallb evaluate (at_node xs (file_indices xs k) p)) (seq lo (hi-lo))=true.
Proof.
 intro B;rewrite forallb_forall;split.
 - intros H p P;apply in_seq in P;rewrite forallb_forall;intros r R;apply In_nth_error in R as [j J].
   assert (K:j<4) by (pose proof (bounded_fanout xs (file_indices xs k) p);assert (j<length (at_node xs (file_indices xs k) p)) by (apply nth_error_Some;congruence);lia).
   specialize (H (j+p*4) ltac:(lia));unfold ordinary in H;rewrite Nat.div_add,Nat.Div0.mod_add,Nat.div_small,Nat.mod_small in H by lia;cbn [Nat.add] in H;now rewrite J in H.
 - intros H i I;assert (K:lo<=i/4<hi) by (pose proof (Nat.div_mod i 4 ltac:(lia));pose proof (Nat.mod_upper_bound i 4 ltac:(lia));lia).
   specialize (H (i/4) ltac:(apply in_seq;lia));rewrite forallb_forall in H;unfold ordinary;
   destruct (nth_error (at_node xs (file_indices xs k) (i/4)) (i mod 4)) as [d|] eqn:E;cbn [bit];auto;apply H;now apply nth_error_In in E.
Qed.
Lemma compact_rows xs k h b sp evaluate:
 (forall i,i<lanes false (length xs)->bit evaluate (row false xs k h b sp i)=true)<->
 forallb (fun p=>forallb evaluate (at_node xs (file_indices xs k) p)) (seq 0 (length xs))=true.
Proof. pose proof (dense xs k evaluate 0 (length xs) ltac:(lia)) as D;rewrite Nat.sub_0_r in D;rewrite <-D;cbn [row lanes];split;intros F i I;apply F;lia. Qed.
Lemma tree_rows xs k h b sp evaluate:h<=length xs->2<=ends xs 2<=length xs->
 (forall i,i<lanes true (length xs)->bit evaluate (row true xs k h b sp i)=true)<->
 (forallb (fun p=>forallb evaluate (at_node xs (file_indices xs k) p)) (seq 2 (ends xs 2-2))=true /\
 forallb (fun j=>evaluate (sort_test (S (sp j)))) (seq 0 h)=true /\
 evaluate (type_test b inline_field (single (raw_at (ends xs 2))))=true).
Proof.
 intros H E;rewrite <-(dense xs k evaluate 2 (ends xs 2) ltac:(lia)),forallb_forall;unfold lanes,row;set (n:=length xs);fold n in H,E;split.
 - intros All;split.
   + intros i I;specialize (All i ltac:(lia));assert (R:2<=i/4<ends xs 2) by (pose proof (Nat.div_mod i 4 ltac:(lia));pose proof (Nat.mod_upper_bound i 4 ltac:(lia));lia).
     rewrite (proj2 (Nat.ltb_lt i (4*n)) ltac:(lia)),(proj2 (Nat.leb_le 2 (i/4)) ltac:(lia)),(proj2 (Nat.ltb_lt (i/4) (ends xs 2)) ltac:(lia)) in All;exact All.
   + split.
     * intros j J;apply in_seq in J;specialize (All (4*n+j) ltac:(lia));rewrite (proj2 (Nat.ltb_ge _ _) (Nat.le_add_r _ _)),(proj2 (Nat.ltb_lt (4*n+j) (5*n)) ltac:(lia)) in All;
       replace (4*n+j-4*n) with j in All by lia;rewrite (proj2 (Nat.ltb_lt j h) ltac:(lia)) in All;exact All.
     * specialize (All (5*n) ltac:(lia));rewrite (proj2 (Nat.ltb_ge (5*n) (4*n)) ltac:(lia)),Nat.ltb_irrefl in All;exact All.
 - intros [Ord [Ranks Last]] i I;destruct (Nat.ltb_spec i (4*n));[destruct (Nat.leb_spec 2 (i/4)),(Nat.ltb_spec (i/4) (ends xs 2));cbn [andb bit];auto;apply Ord;pose proof (Nat.div_mod i 4 ltac:(lia));pose proof (Nat.mod_upper_bound i 4 ltac:(lia));lia|].
   destruct (Nat.ltb_spec i (5*n)),(Nat.ltb_spec (i-4*n) h);cbn [bit];auto;apply Ranks,in_seq;lia.
Qed.
