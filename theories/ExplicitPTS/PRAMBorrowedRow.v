From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Intervals ClosedTarget Framing CompactScope CompactRecords PairSchedule CompactViews ParallelJudgments RecordRequests RAMLayout RAMPlacement RAMFileLayout RAMParents RAMFrameLanes
 RAMEraseStorage OperandArena RawIntervals RequestSlots RequestFormat RequestSources
 PRAMClosed PRAMNames PRAMTables PRAMClassifier PRAMApply PRAMPattern PRAMRows PRAMBatch PRAMDispatch PRAMDirectory PRAMMatrixFile
 PRAMOperands PRAMRectFirst PRAMRectExact PRAMViews PRAMChecks PRAMScan PRAMProgram PRAMState PRAMExpressions PRAMColumns PRAMKernels PRAMMatrix
 PRAMWords PRAMWordEval PRAMAtomic PRAMAtomicRun PRAMBaseData PRAMSourceCode PRAMOrdinaryRows PRAMRectangle PRAMCache PRAMFreshRun
 PRAMApplication PRAMAppDecision PRAMCacheReads PRAMController PRAMProbeLevels PRAMPaths RAMForestDirectory
 PRAMSlotBudget PRAMDecodedOpen PRAMAppRows PRAMControllerData PRAMControllerInput.
Import ListNotations.

Lemma use_at xs p:has_use xs p=match tag_at xs p with Some (eUse _)=>true|_=>false end.
Proof. unfold has_use;rewrite (proj1 (RequestSlots.meta xs p));destruct (tag_at xs p) as [t|];[destruct t|];reflexivity. Qed.
Lemma region_index d t T:indexed_target d t T->target_region (rows d) (PRAMDispatch.ends d) (ptr d t) T.
Proof. intros (pre&post&front&back&lev&Pos&Len&Align&Cells&Sizes);exists pre,post,front,back,lev;auto. Qed.
Local Opaque PRAMKernels.step PRAMKernels.semantics.
Theorem borrowed_result xs f D w high q fresh s r site p j t x y:
 let d:=RAMEraseStorage.arena xs w high (table xs f) in let a:=data_for xs (RAMEraseStorage.value xs) in let n:=length xs in let z:=length (rows d) in
 CompactRecords.represents xs f->scoped_file f=true->prefix_ok xs s 55->framed_region xs->physical_tree xs->
 r<q->descriptor xs D site (Some (type_test p (statement_field j) (single (raw_at t)))) s r->
 RecordRequests.source xs D p=applied x y->shared_inputs xs d a site p (applied x y) j (raw_at t)->
 width_ok d->memory_image w high (rows d) (PRAMDispatch.ends d) s->
 prefix (fresh_width (table_input false n z s)) q<=fresh->
 let result:=simple_input false n q z fresh s 275 r in PRAMAtomicRun.binary result /\
 (result=1<->demand_value (Some (beta (fetch a x) (fetch a y))) (fetch a (raw_at t))=true).
Proof.
 intros d a n z X Scope Dir F Tree R Des View Shared [Fit Depth] IM Room result;
 set (m:=table_input false n z s);destruct (all_states false n q z 0 fresh s) as [Permanent _];fold m in Permanent,Room;
 pose proof (file_bases _ w high (table xs f) s F Tree IM) as B;fold d a in B;
 pose proof (source_described _ _ _ _ _ _ Des) as V;cbn [operand] in V;rewrite View in V;destruct V as [Kind [Body Arg]];
 destruct (target_described _ _ _ _ _ _ _ Des eq_refl) as [_ Target];
 destruct (application_addresses _ _ _ _ _ View) as (b&arg&->&->);
 pose proof (Des RequestFormat.owner) as Owner;change (s 327 r=site) in Owner;
 pose proof (Des RequestFormat.operation) as Op;change (s 320 r=(if has_use xs p then 5 else 4)) in Op;rewrite use_at in Op;
 assert (Read:forall ptr0,width_word s (encode (RequestSources.ptr xs) ptr0)=ClosedTarget.size (fetch a ptr0)) by
   (intro b0;exact (proj1 (source_natural _ _ _ _ _ _ _ IM (B b0)))).
 assert (Half:forall j0,2*j0/2=j0) by (intro;rewrite Nat.mul_comm,Nat.div_mul by lia;reflexivity).
 assert (MX:memory_image w high (rows d) (PRAMDispatch.ends d) m) by (eapply shared_image;[exact Permanent|exact IM]).
 assert (MW:forall code,width_word m code=width_word s code) by (intro;apply width_kept;intro;apply Permanent;left;lia).
 destruct Shared as [Placed [Width [Closed [Argument [Count Where]]]]].
 assert (Fresh:s 320 r=4->indexed_target d (raw_at t) (fetch a (raw_at t))->
   PRAMAtomicRun.binary result /\(result=1<->demand_value (Some (beta (fetch a (raw_at b)) (fetch a (erased_at arg)))) (fetch a (raw_at t))=true)).
 { intros Active Index;
   assert (TR:target_region (rows d) (PRAMDispatch.ends d) (m 325 r/2) (fetch a (raw_at t))) by
    (rewrite (Permanent 325 ltac:(right;lia)),Target;cbn [encode];rewrite Half;exact (region_index _ _ _ Index));
   assert (BR:resident (rows d) (m 322 r/2) (fetch a (raw_at b))) by
    (rewrite (Permanent 322 ltac:(right;lia)),Body;cbn [encode];rewrite Half;exact (even_resident _ _ _ _ (B (raw_at b))));
   assert (AR:PRAMPaths.placed (text d) (m 323 r/2) (fetch a (erased_at arg))) by
    (rewrite (Permanent 323 ltac:(right;lia)),Arg;cbn [encode];now rewrite Half);
   destruct (fresh_application q fresh w high (rows d) (PRAMDispatch.ends d) m r (fetch a (raw_at b)) (fetch a (erased_at arg)) (fetch a (raw_at t)) R
    ltac:(rewrite Permanent by (right;lia);exact Active) ltac:(rewrite Permanent by (right;lia);exact Kind) Room Fit Depth MX
    ltac:(rewrite MW,(Permanent 322 ltac:(right;lia)),Body;apply Read)
    ltac:(rewrite MW,(Permanent 323 ltac:(right;lia)),Arg;apply Read)
    ltac:(rewrite MW,(Permanent 325 ltac:(right;lia)),Target;apply Read) BR AR TR Closed) as [Bit E];
   split;[exact Bit|cbn [demand_value];rewrite compare_view_exact;exact E]. }
 destruct (tag_at xs p) as [op|] eqn:Tag;[destruct op|];try solve [apply Fresh;assumption].
 destruct Where as [Bound [Site (bx&dy&Src&Tgt&E&G)]];
 destruct (cached_application xs f s (RAMEraseStorage.cells xs) (RAMEraseStorage.widths xs) (RAMEraseStorage.position xs)
    (RAMEraseStorage.extent xs) w high q fresh r site name j bx dy (fetch a (erased_at arg))
   X Scope Dir R Op Owner Bound Site Src Tgt Fit Depth IM
   ltac:(rewrite E,Body;apply Read) ltac:(rewrite G,Target;apply Read) ltac:(rewrite Arg;apply Read)
   ltac:(rewrite Arg;cbn [encode];rewrite Half;exact Argument)) as [Bit V];
 split;[exact Bit|cbn [demand_value];rewrite compare_view_exact;rewrite E,G in V;exact V].
Qed.
