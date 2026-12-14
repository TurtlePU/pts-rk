From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RAMInput RAMCode RAMLayout RAMPlacement RAMFileLayout RAMFrameLanes FrameDriver RAMParents RAMScopeFields FileBindings
 TreeScopeBanks CompactViews CompactScope CompactRecords ParallelJudgments RecordRequests RecordContents RecordDecision ClosedTarget Intervals FileRankDriver
 RAMEraseStorage RAMEraseArena RAMEraseDriver OperandArena RawIntervals RAMForestDirectory RequestFormat RequestSources RequestDecode RequestLayout RequestBudget RequestDecision RequestSlots RequestMachine
 PRAMClosed PRAMNames PRAMTables PRAMClassifier PRAMOperands PRAMRectFirst PRAMRectExact PRAMViews PRAMChecks PRAMScan PRAMProgram PRAMState PRAMExpressions PRAMColumns PRAMKernels PRAMMatrix
 PRAMHeads PRAMDispatch PRAMMatrixFile PRAMFreshRun PRAMSlotBudget PRAMControllerInput PRAMControllerData
 PRAMController PRAMInputBounds PRAMDirectory PRAMFile PRAMLocalDecision PRAMInputDecision RAMPathKernel PRAMFleetDriver PRAMCache PRAMControllerRate PRAMControllerRun MachineRun.
Import ListNotations.

Definition program (mode:bool) n:=RequestMachine.program mode n++PRAMFleetDriver.program mode n.
Lemma retained_format mode xs f k h cat a s:format_input mode xs f k h cat a->below 310 s a->format_input mode xs f k h cat s.
Proof. unfold format_input;destruct mode;[auto|intros [Sc [H [C [T [E [G [V Out]]]]]]] K];
 split;[exact Sc|split;[exact H|split;[exact C|]]];split;[intros;rewrite K by lia;apply T|];
 split;[intros;rewrite K by lia;apply E|split;[intros;rewrite K by lia;apply G|split;[rewrite K by lia;exact V|intros;rewrite K by lia;auto]]].
Qed.
Local Opaque PRAMState.run.
Theorem named_controller mode xs f k bits cat s:
 let n:=length xs in let w:=4+bits in let hi:=S n in let d:=RAMEraseStorage.arena xs w hi cat in let D:=file_indices xs k in
 let a:=data_for xs (RAMEraseStorage.value xs) in let ranks:=fun p=>decode_rank (s 207 p) in
 CompactRecords.represents xs f->source_root mode xs->format_input mode xs f k (s 38 0) cat s->inputs_fit bits xs->
 memory_image w hi (rows d) (PRAMDispatch.ends d) s->ports xs k s RequestMachine.end_offset->(forall p,p<n->s 40 p=parents xs p)->
 let cs:=program mode n in Forall legal_stage (history cs s) /\(run cs s 333 0=0 \/run cs s 333 0=1) /\
 (run cs s 333 0=1<->RequestDecision.accepts xs k mode (s 38 0) (s 36 0) (s 37) (RecordDecision.test xs D a ranks)) /\
 time cs<=RequestMachine.budget mode+PRAMFleetDriver.cost mode n /\
 effort cs<=RequestLayout.lanes mode n*RequestMachine.budget mode+48*(n+1)*width_factor mode n*PRAMFleetDriver.cost mode n.
Proof.
 intros n w hi d D a ranks Rep Root Format Words IM Meta Parent cs;
 set (load_rows:=RequestMachine.program mode n);set (u:=run load_rows s);set (check:=PRAMFleetDriver.program mode n).
 destruct (publish_requests mode xs k s Meta) as [Desc [Keep [Leg [Charge Depth]]]];fold n load_rows u in Desc,Keep,Leg,Charge,Depth.
 assert (K:below 310 u s) by (intros p P i;apply Keep,P).
 assert (IU:memory_image w hi (rows d) (PRAMDispatch.ends d) u) by (apply (image_transfer _ _ _ _ _ _ IM);intros p V;apply K;lia).
 destruct (decoding _ _ _ _ Meta) as [Tags [Ends [Args Count]]].
 destruct (full_controller mode xs f k (s 38 0) (s 36 0) (s 37) bits cat u Rep Root (retained_format _ _ _ _ _ _ _ _ Format K) Words IU
  ltac:(intro i;rewrite K by lia;apply Tags) ltac:(intro i;rewrite K by lia;apply Ends)
  ltac:(intro i;rewrite K by lia;apply Args) ltac:(intros i I;rewrite K by lia;apply Parent,I)
  Desc) as [L [Bit Correct]];fold n check a D in L,Bit,Correct.
 assert (Final:cs=load_rows++check) by reflexivity;rewrite Final,history_app,run_app;fold u.
 split;[apply Forall_app;split;assumption|split;[exact Bit|split]].
 - assert (V:forall v,contents a (fun p=>decode_rank (u 207 p)) v=contents a ranks v) by
   (intros [];cbn [contents];try reflexivity;unfold ranks;now rewrite K by lia).
   assert (T:forall r,test xs D a (fun p=>decode_rank (u 207 p)) r=test xs D a ranks r) by
    (intros [];cbn [test];now rewrite ?V).
   rewrite Correct;unfold RequestDecision.accepts;split;intros All i I;specialize (All i I);
   destruct (RequestLayout.row mode xs k (s 38 0) (s 36 0) (s 37) i) as [r|];cbn [bit] in *;try exact All;
   first [rewrite <-T;exact All|rewrite T;exact All].
 - destruct (append_charge load_rows check) as [E T];rewrite E,T;destruct (PRAMFleetDriver.program_cost mode n) as [C W];fold check in C,W;split;apply Nat.add_le_mono;assumption.
Qed.
