From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import RecordRequests Framing RAMLayout RAMPlacement RAMFileLayout RAMParents RAMFrameLanes CompactRecords RawIntervals OperandArena RAMEraseStorage
 RequestSources RequestFormat PRAMNames PRAMTables PRAMClassifier PRAMClosed PRAMOperands PRAMRectExact PRAMChecks PRAMBaseData
 PRAMWords PRAMWordEval PRAMSlotBudget PRAMOrdinaryRows PRAMFreshRun PRAMDispatch PRAMCache PRAMControllerData
 PRAMScan PRAMProgram PRAMState PRAMMatrix PRAMStepOpen PRAMStepBudget PRAMController.
Import ListNotations.

Definition shares_input (s z:store):=forall d,permanent d->forall j,z d j=s d j.
Lemma shared_descriptor s z xs D own req i:shares_input s z->descriptor xs D own req s i->descriptor xs D own req z i.
Proof. intros K H a;rewrite K;[apply H|destruct a;right;cbn [RequestFormat.port];lia]. Qed.
Lemma shared_image s z w top rows sizes:shares_input s z->memory_image w top rows sizes s->memory_image w top rows sizes z.
Proof. intros S IM;apply (image_transfer _ _ _ _ _ _ IM);intros p P;apply S;unfold permanent;lia. Qed.
Lemma all_states mode n q arena cap fresh s:shares_input s (table_input mode n arena s) /\
 shares_input s (fresh_input mode n q arena fresh s) /\shares_input s (simple_input mode n q arena fresh s) /\
 shares_input s (ordinary_input mode n q arena fresh s) /\shares_input s (ends_input mode n q arena cap fresh s) /\
 shares_input s (flags_input mode n q arena cap fresh s) /\shares_input s (steps_input mode n q arena cap fresh s).
Proof. repeat split;intros d P j;pose proof (register_flow mode n q arena cap fresh s d P j);tauto. Qed.
Theorem worker_caps mode xs D own req q cap fresh w high cat s:
 let d:=RAMEraseStorage.arena xs w high cat in let a:=data_for xs (RAMEraseStorage.value xs) in let n:=length xs in let z:=length (rows d) in
 framed_region xs->physical_tree xs->memory_image w high (rows d) (PRAMDispatch.ends d) s->
 (forall i,i<q->descriptor xs D (own i) (req i) s i)->
 prefix (fun i=>PRAMSlotBudget.fee xs D a (req i)) q<=cap->prefix (fun i=>PRAMSlotBudget.fee xs D a (req i)) q<=fresh->
 prefix (width_at (ordinary_input mode n q z fresh s)) q<=cap /\prefix (fresh_width (table_input mode n z s)) q<=fresh.
Proof.
 intros d a n z F T IM Des CC FC;destruct (all_states mode n q z cap fresh s) as [K [_ [_ [L _]]]].
 assert (Common:forall u,shares_input s u->forall x,width_word u (encode (RequestSources.ptr xs) x)=ClosedTarget.size (fetch a x)).
 { intros u Keep x;pose proof (shared_image _ _ _ _ _ _ Keep IM) as Mem;pose proof (file_bases _ w high cat u F T Mem x) as B;
   exact (proj1 (source_natural _ _ _ _ _ _ _ Mem B)). }
 split;[eapply Nat.le_trans;[|exact CC];apply prefix_le;intros i I;apply (ordinary_bound xs D (own i) (req i) _ i a);[eapply shared_descriptor;[exact L|apply Des,I]|now apply Common]|
        eapply Nat.le_trans;[|exact FC];apply prefix_le;intros i I;apply (fresh_bound xs D (own i) (req i) _ i a);[eapply shared_descriptor;[exact K|apply Des,I]|now apply Common]].
Qed.
