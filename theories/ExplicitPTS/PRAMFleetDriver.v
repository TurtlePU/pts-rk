From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RAMInput RAMCode RAMLayout RAMPlacement RAMFileLayout RAMFrameLanes FrameDriver RAMParents RAMScopeFields FileBindings
 TreeScopeBanks CompactViews CompactScope CompactRecords ParallelJudgments RecordRequests RecordContents RecordDecision ClosedTarget Intervals FileRankDriver
 RAMEraseStorage RAMEraseArena RAMEraseDriver RAMEraseRates OperandArena RawIntervals RAMForestDirectory RequestFormat RequestSources RequestDecode RequestLayout RequestBudget RequestDecision
 PRAMClosed PRAMNames PRAMTables PRAMClassifier PRAMOperands PRAMRectFirst PRAMRectExact PRAMViews PRAMChecks PRAMScan PRAMProgram PRAMState PRAMExpressions PRAMColumns PRAMKernels PRAMMatrix
 PRAMHeads PRAMDispatch PRAMMatrixFile PRAMFreshRun PRAMSlotBudget PRAMControllerInput PRAMControllerData
 PRAMController PRAMInputBounds PRAMDirectory PRAMFile PRAMLocalDecision PRAMInputDecision RAMPathKernel RAMPhysicalVerdict PRAMControllerRate PRAMControllerRun MachineRun.
Import ListNotations.

Definition program (mode:bool) n:=let cap:=10*(n+1) in PRAMController.execute mode n (RequestLayout.lanes mode n) (size_for n) cap cap n.
Definition cost mode n:=controller_fee mode*(10+2*scan_depth (n+1)).
Lemma width_arena xs w top cat:length (text (RAMEraseStorage.arena xs w top cat))=size_for (length xs).
Proof. unfold text,section_text;rewrite length_map;change (length (physical_cells xs)=size_for (length xs));apply (proj1 (stride_correct xs)). Qed.
Lemma program_cost mode n:time (program mode n)<=cost mode n /\effort (program mode n)<=48*(n+1)*width_factor mode n*cost mode n.
Proof. unfold program,cost;destruct (controller_rate mode n (RequestLayout.lanes mode n) (size_for n) (10*(n+1)) (10*(n+1)) n
 ltac:(destruct mode;cbn [RequestLayout.lanes];lia) (RAMEraseRates.padded_bound n) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _));auto. Qed.
Theorem full_controller mode xs f k h b sp bits cat s:
 let n:=length xs in let w:=4+bits in let hi:=S n in let q:=RequestLayout.lanes mode n in let d:=RAMEraseStorage.arena xs w hi cat in
 let D:=file_indices xs k in let a:=data_for xs (RAMEraseStorage.value xs) in let ranks:=fun p=>decode_rank (s 207 p) in
 CompactRecords.represents xs f->source_root mode xs->format_input mode xs f k h cat s->inputs_fit bits xs->
 memory_image w hi (rows d) (PRAMDispatch.ends d) s->(forall p,s 1 p=tags xs p)->(forall p,s 2 p=RAMFrameLanes.ends xs p)->
 (forall p,s 3 p=args xs p)->(forall p,p<n->s 40 p=parents xs p)->
 (forall i,i<q->descriptor xs D (site mode n i) (RequestLayout.row mode xs k h b sp i) s i)->
 let cs:=program mode n in Forall legal_stage (history cs s) /\(run cs s 333 0=0 \/run cs s 333 0=1) /\
 (run cs s 333 0=1 <->RequestDecision.accepts xs k mode h b sp (RecordDecision.test xs D a ranks)).
Proof.
 intros n w hi q d D a ranks Rep Root Format Words IM Tags Ends Args Parents Des cs.
 assert (F:framed_region xs) by (apply (every_record Framing.library),framing_exact,Rep).
 pose proof (origin_file _ _ Rep) as Tree;pose proof (raw_width xs bits cat Words) as Width;fold n w hi d in Width.
 assert (Paths:reads_paths xs a) by (exact (proj2 (proj2 (contents_laws xs)))).
 set (cap:=10*(n+1));set (req:=RequestLayout.row mode xs k h b sp).
 pose proof (nonpath_rows mode xs f k h b sp bits cat s Rep Format Words IM Des) as Non;
 fold n w hi d q cap D a req ranks in Non;
 assert (Len:length (text d)=length (rows d)) by (unfold text,section_text;apply length_map).
 rewrite <-Len in Non.
 destruct (controller_exact xs w hi cat mode k h b sp a ranks cap cap s F Tree Root Paths (proj1 Width) IM Tags Ends Args Parents Des
   Non) as [Legal [Bit Result]];
 cbv zeta in Legal,Bit,Result;fold n d q D req in Legal,Bit,Result;
 pose proof (width_arena xs w hi cat) as H;fold d n in H;rewrite H in Legal,Bit,Result;
 split;[exact Legal|split;[exact Bit|]];change (run (PRAMController.execute mode n q (size_for n) cap cap n) s 333 0=1<->RequestDecision.accepts xs k mode h b sp (RecordDecision.test xs D a ranks));rewrite Result;unfold RequestDecision.accepts;fold n q D req;split;intros All i I;specialize (All i I);
 destruct (req i);exact All.
Qed.
