From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RAMInput RAMCode RAMLayout RAMPlacement RAMFileLayout RAMFrameLanes CompactMachine
 CompactRecords ClosedTarget MarkedCursor CompactViews ParallelJudgments RecordRequests FileBindings RecordDecision PRAMScan PRAMDispatch
 PRAMFleet PRAMPhysicalBudget TreePlan TreeSpine TreeEncoding RequestLayout.
Import ListNotations.

Definition fee xs D a opt:=match opt with Some r=>charge xs D a r|None=>1 end.
Lemma positive xs D a r:1<=fee xs D a r.
Proof. destruct r as [[p|p o f|x y|x y|]|];cbn [fee charge];try lia;destruct o,f;cbn [charge];try lia;
 destruct (source xs D p);try lia;destruct (tag_at xs p) as [t|];try destruct t;lia. Qed.
Lemma compare_window f g n p:(forall i,p<=i<p+n->f i<=g i)->window f p n<=window g p n.
Proof. revert p;induction n;intros p H;[cbn;lia|rewrite !window_cons;pose proof (H p ltac:(lia));pose proof (IHn (S p) ltac:(intros;apply H;lia));lia]. Qed.
Lemma flat_window f p n:(forall i,p<=i<p+n->f i=1)->window f p n=n.
Proof. revert p;induction n;intros p H;[reflexivity|rewrite window_cons,H by lia;rewrite IHn by (intros;apply H;lia);lia]. Qed.
Lemma prefix_window f n:prefix f n=window f 0 n.
Proof. induction n;[reflexivity|cbn [prefix];rewrite IHn;replace (S n) with (n+1) by lia;rewrite window_app;cbn [window fold_right seq Nat.add];lia]. Qed.
Theorem row_budget mode xs k a f h b sp:CompactRecords.represents xs f->reads_raw xs a->reads_paths xs a->
 (mode=true->size (RecordRequests.ordinary a (RAMFrameLanes.ends xs 2))<=length xs)->let n:=length xs in let D:=file_indices xs k in
 PRAMScan.prefix (fun i=>fee xs D a (row mode xs k h b sp i)) (lanes mode n)<=10*(n+1).
Proof.
 intros X R T End n D;pose proof (physical_file_budget xs D a f X R T) as F;
 change (window (weight xs D a) 0 (4*n)<=8*n) in F;rewrite prefix_window;destruct mode;[|change (window (weight xs D a) 0 (4*n)<=10*(n+1));lia].
 set (cost:=fun i=>fee xs D a (row true xs k h b sp i));change (window cost 0 (5*n+1)<=10*(n+1));replace (5*n+1) with (4*n+(n+1)) by lia;
 rewrite !window_app;change (window cost 0 (4*n)+(window cost (4*n) n+window cost (4*n+n) 1)<=10*(n+1)).
 assert (First:window cost 0 (4*n)<=window (weight xs D a) 0 (4*n)).
 { apply compare_window;intros i I;unfold cost,row;fold n;rewrite (proj2 (Nat.ltb_lt i (4*n)) ltac:(lia));destruct ((2<=?i/4)&&(i/4<?RAMFrameLanes.ends xs 2));
   [apply Nat.le_refl|apply (positive xs D a (slot xs D i))]. }
 assert (Second:window cost (4*n) n=n).
 { apply flat_window;intros i I;unfold cost,row;fold n;rewrite (proj2 (Nat.ltb_ge i (4*n)) ltac:(lia)),(proj2 (Nat.ltb_lt i (5*n)) ltac:(lia));destruct (i-4*n<?h);reflexivity. }
 assert (Last:window cost (4*n+n) 1=1+size (RecordRequests.ordinary a (RAMFrameLanes.ends xs 2))).
 { change (cost (4*n+n)+0=1+size (RecordRequests.ordinary a (RAMFrameLanes.ends xs 2)));unfold cost,row;fold n;rewrite (proj2 (Nat.ltb_ge (4*n+n) (4*n)) ltac:(lia)),(proj2 (Nat.ltb_ge (4*n+n) (5*n)) ltac:(lia));cbn [fee charge value fetch];lia. }
 specialize (End eq_refl);lia.
Qed.
