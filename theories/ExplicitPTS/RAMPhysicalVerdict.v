From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RecordCodec FrameDriver RecordRequests RecordDecision RecordContents CompactRecords CompactMachine CompactScope
 RawIntervals OperandArena FileCosts ParallelJudgments RAMFrameLanes RAMParents RAMAncestors RAMFileLayout FileBindings
 PRAMKernels PRAMMatrix PRAMController PRAMControllerRun PRAMClassifier PRAMDispatch PRAMRectExact PRAMState PRAMNames
 PRAMSlotBudget PRAMLocalDecision PRAMHeads PRAMControllerInput PRAMScan RequestFormat RequestDecode RequestLayout RAMEraseStorage RAMPathSteps RAMPathKernel RAMPathController PRAMProgram.
Lemma live_word_spec x:live_word x=true<->x<>0.
Proof. unfold live_word;rewrite negb_true_iff,Nat.eqb_neq;reflexivity. Qed.
Lemma all_steps data n:forallb (fun i=>live_word (data i)) (seq 0 n)=true <-> forall i,i<n->data i<>0.
Proof. rewrite forallb_forall;split;intros H i I;[apply live_word_spec,H,in_seq;lia|apply live_word_spec,H;apply in_seq in I;lia]. Qed.
Lemma nonzero_bit b:Nat.b2n b<>0->b=true. Proof. destruct b;intros H;[reflexivity|exfalso;exact (H eq_refl)]. Qed.
Theorem controller_exact xs w top cat mode k h b sp a ranks cap fresh s:
 let d:=RAMEraseStorage.arena xs w top cat in let n:=length xs in let q:=RequestLayout.lanes mode n in let req:=row mode xs k h b sp in
 let ts:=length (text d) in let z:=semantics (schedule mode n q ts cap fresh n) s in let cs:=PRAMController.execute mode n q ts cap fresh n in
 framed_region xs->physical_tree xs->source_root mode xs->reads_paths xs a->PRAMNames.fits w (text d)->
 memory_image w top (rows d) (PRAMDispatch.ends d) s->(forall i,s 1 i=tags xs i)->(forall i,s 2 i=RAMFrameLanes.ends xs i)->
 (forall i,s 3 i=args xs i)->(forall i,i<n->s 40 i=parents xs i)->
 (forall i,i<q->descriptor xs (file_indices xs k) (site mode n i) (req i) s i)->
 (forall i,i<q->(forall l r,req i<>Some (path_test l r))->z 279 i=Nat.b2n (answer_of xs (file_indices xs k) a ranks (req i)))->
 Forall legal_stage (history cs s) /\(run cs s 333 0=0 \/run cs s 333 0=1) /\
 (run cs s 333 0=1 <->forall i,i<q->answer_of xs (file_indices xs k) a ranks (req i)=true).
Proof.
 intros d n q req ts z cs F Tree Root Read Fit Image Op End Arg Parent Des Non.
 destruct (controller_answer mode n q ts cap fresh n s) as [Legal [Bit All]];fold z cs in Legal,Bit,All;split;[exact Legal|split;[exact Bit|]].
 pose proof (controller_paths xs w top cat mode k h b sp a cap fresh s F Tree Root Read Fit Image Op End Arg Parent Des) as Path;fold d n q req ts z in Path.
 rewrite all_steps in Path;rewrite All.
 split.
 - intros [Rows Steps];assert (Marks:forall i,i<q->marked_rows a (req i)=true).
   { apply Path;split;[intros i I;destruct (req i) as [[p|p o fo|u v|p v|]|];try reflexivity;now apply live_word_spec,Rows|exact Steps]. }
   intros i I;specialize (Marks i I);destruct (req i) as [[p|p o fo|u v|p v|]|] eqn:R.
   all:try exact Marks.
   all:pose proof (Non i I ltac:(intros l r;rewrite R;discriminate)) as W;pose proof (Rows i I) as OK;rewrite W,R in OK;exact (nonzero_bit _ OK).
 - intro Accept;assert (Marks:forall i,i<q->marked_rows a (req i)=true).
   { intros i I;specialize (Accept i I);destruct (req i) as [[p|p o fo|u v|p v|]|];auto. }
   destruct (proj2 Path Marks) as [Rows Steps];split;[|exact Steps].
   intros i I;specialize (Rows i I);specialize (Accept i I);destruct (req i) as [[p|p o fo|u v|p v|]|] eqn:R.
   all:try solve [apply live_word_spec;exact Rows].
   all:rewrite (Non i I ltac:(intros l r;rewrite R;discriminate)),R,Accept;discriminate.
Qed.
Theorem physical_verdict xs w top cat mode k h b sp ranks cap fresh s:
 let d:=RAMEraseStorage.arena xs w top cat in let a:=data_for xs (RAMEraseStorage.value xs) in let D:=file_indices xs k in
 let n:=length xs in let q:=RequestLayout.lanes mode n in let req:=row mode xs k h b sp in let own:=site mode n in
 let z:=length (rows d) in let cs:=PRAMController.execute mode n q z cap fresh n in
 framed_region xs->physical_tree xs->source_root mode xs->width_ok d->memory_image w top (rows d) (PRAMDispatch.ends d) s->
 (forall i,s 1 i=tags xs i)->(forall i,s 2 i=RAMFrameLanes.ends xs i)->(forall i,s 3 i=args xs i)->(forall i,i<n->s 40 i=parents xs i)->
 (forall i,i<q->descriptor xs D (own i) (req i) s i)->
 (forall i p,i<q->RequestFormat.operand xs D (req i)=component_rank p->s 207 p=encoded (ranks p))->
 (forall i,i<q->statement_data mode xs D w top cat s (own i) (req i))->
 prefix (fun i=>PRAMSlotBudget.fee xs D a (req i)) q<=cap->prefix (fun i=>PRAMSlotBudget.fee xs D a (req i)) q<=fresh->
 Forall legal_stage (history cs s) /\(run cs s 333 0=0 \/run cs s 333 0=1) /\
 (run cs s 333 0=1 <->forall i,i<q->answer_of xs D a ranks (req i)=true).
Proof.
 intros d a D n q req own z cs F Tree Root Word Image T E A P Des Rank Statements CC FC.
 pose proof (worker_caps mode xs D own req q cap fresh w top cat s F Tree Image Des CC FC) as [Room Budget];fold d a n z in Room,Budget.
 assert (Read:reads_paths xs a) by (apply (proj2 (proj2 (contents_laws xs)))).
 assert (Length:length (text d)=z) by (unfold text,section_text,z;apply length_map).
 assert (Size:0<z) by (change (0<length (RawIntervals.raw_cells xs++cells xs));rewrite length_app,prefix_size;lia).
 pose proof (controller_exact xs w top cat mode k h b sp a ranks cap fresh s F Tree Root Read (proj1 Word) Image T E A P Des) as Result.
 fold d D n q req in Result;rewrite Length in Result;apply Result.
 intros i I Other;apply (typed_row mode xs D w top cat q cap fresh n s i (own i) (req i) ranks F Tree Word Image Size I (Des i I)).
 - apply regular_row.
 - exact Other.
 - intros p Eq;exact (Rank i p I Eq).
 - apply Statements,I.
 - exact Room.
 - exact Budget.
Qed.
