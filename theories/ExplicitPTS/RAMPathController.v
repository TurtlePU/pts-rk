From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RecordCodec FrameDriver RecordRequests PRAMFile CompactRecords CompactMachine CompactScope ClosedTarget CompactViews
 RawIntervals OperandArena FileCosts ParallelJudgments RAMFrameLanes RAMParents RAMAncestors RAMFileLayout FileBindings FileRankDriver
 PRAMKernels PRAMMatrix PRAMController PRAMClassifier PRAMDispatch PRAMRectExact PRAMState PRAMNames PRAMPaths
 PRAMTrails PRAMStepCells PRAMStepBudget PRAMDescriptors PRAMControllerData PRAMControllerInput PRAMSlotBudget
 PRAMRowFlag PRAMExpressions RequestLayout RequestFormat RAMEraseStorage RAMPathSteps RAMPathKernel.
Definition active_row r v:=match r with Some (path_test _ _)=>live_word v|_=>true end.
Theorem controller_paths xs w top cat mode k h b sp a cap fresh s:
 let d:=RAMEraseStorage.arena xs w top cat in let n:=length xs in let q:=lanes mode n in let req:=row mode xs k h b sp in
 let ts:=length (text d) in let z:=semantics (schedule mode n q ts cap fresh n) s in
 framed_region xs->physical_tree xs->source_root mode xs->reads_paths xs a->PRAMNames.fits w (text d)->
 memory_image w top (rows d) (PRAMDispatch.ends d) s->(forall i,s 1 i=tags xs i)->(forall i,s 2 i=RAMFrameLanes.ends xs i)->
 (forall i,s 3 i=args xs i)->(forall i,i<n->s 40 i=parents xs i)->
 (forall i,i<q->descriptor xs (file_indices xs k) (site mode n i) (req i) s i)->
 ((forall i,i<q->active_row (req i) (z 279 i)=true) /\forallb (fun i=>live_word (z 277 i)) (seq 0 n)=true <->
 forall i,i<q->marked_rows a (req i)=true).
Proof.
 intros d n q req ts z F Tree Root Read Fit Image Op End Arg Parent Des.
 set (es:=ends_input mode n q ts cap fresh s);set (ss:=steps_input mode n q ts cap fresh s);set (fs:=flags_input mode n q ts cap fresh s).
 destruct (all_states mode n q ts cap fresh s) as [_ [_ [_ [_ [E [G U]]]]]];fold es fs ss in E,G,U.
 assert (Pull:forall i p v,i<q->req i=Some (path_test p v)->es 322 i=p /\es 323 i=v).
 { intros i p v I R;pose proof (shared_descriptor _ _ _ _ _ _ _ E (Des i I)) as D;rewrite R in D;split;[exact (D source1)|exact (D source2)]. }
 pose proof (kernel_paths xs w top (cells xs) (RAMEraseStorage.widths xs) (position xs) (extent xs) cat mode k h b sp a ss es F Tree Root Read Fit
  (shared_image _ _ _ _ _ _ U Image) (shared_image _ _ _ _ _ _ E Image)
  ltac:(intro j;rewrite U by (left;lia);apply Op) ltac:(intro j;rewrite U by (left;lia);apply End)
  ltac:(intro j;rewrite U by (left;lia);apply Arg) ltac:(intros j J;rewrite U by (left;lia);apply Parent,J)
  ltac:(intro j;rewrite E by (left;lia);apply End) ltac:(intros j J;rewrite E by (left;lia);apply Parent,J) Pull) as Path.
 fold d n q ts req in Path;rewrite <-Path.
 assert (Rows:forall i,i<q->active_row (req i) (z 279 i)=final_rows q ts es (req i) i).
 { intros i I;destruct (req i) as [[p|p o fo|u v|p v|]|] eqn:R;try reflexivity.
   pose proof (Des i I) as D;rewrite R in D;pose proof (D operation) as Code;change (s 320 i=6) in Code.
   unfold active_row,final_rows,z;now rewrite path_row by assumption. }
 assert (Steps:forall i,live_word (z 277 i)=step_bit n n ts mode ss i).
 { intro i;unfold z,step_bit;rewrite schedule_steps;reflexivity. }
 rewrite (FileRankDriver.all_equal _ _ (seq 0 n) Steps).
 split;intros [A B];split;try assumption.
 - intros i I;etransitivity;[symmetry;exact (Rows i I)|exact (A i I)].
 - intros i I;etransitivity;[exact (Rows i I)|exact (A i I)].
Qed.
