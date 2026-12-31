From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RAMInput RAMCode RAMLayout RAMPlacement RAMFileLayout RAMFrameLanes RAMScopeFields RecordCodec FrameDriver
 TreeEncoding TreeKeys TreeCount TreeMove TreeDriver TreeLandmarks TreeSpine TreeScopeBanks TreeScopeDriver
 RequestSources RequestSlots RAMCompactPreparation RAMPreparedCarry RAMScopeCarry RAMScratchTape
 PRAMScan PRAMProgram PRAMState PRAMExpressions PRAMColumns PRAMControllerRun MachineRun.
Import ListNotations.

Definition scratch_words (ws:list nat) m:=RAMScratchTape.tape (length ws/4) (run (mark (length ws)) m).
Definition program words bits:=let n:=words/4 in mark words++RAMCompactPreparation.program (4*n) bits++TreeScopeDriver.program n.
Definition scope_cost n:=per_lane+32*(scan_depth n+2).
Definition time_bound n bits:=TreeDriver.total n+10+RAMCompactPreparation.time_bound n bits+scope_cost n.
Definition work_bound n bits:=(n+1)*(TreeDriver.total n+10)+RAMCompactPreparation.work_bound n bits+(n+1)*scope_cost n.
Record ready ws bits m (z:store):Prop:={
 file_image:RAMCompactPreparation.prepared (scratch_words ws m) bits z;
 format_bit:z 39 0=Nat.b2n (aligned ws && framed Framing.claim (records ws));
 context_height:z 38 0=depth (records ws);
 scope_bit:z 33 0=1 <->TreeScopeBanks.flag (records (scratch_words ws m)) (z 38 0)=true;
 relocation:forall q,records ws=emit 0 (original q) []->let ys:=emit 0 (scratch q) [] in let d:=length (forward (declarations q)) in
   scratch_words ws m=RecordCodec.encode ys /\z 36 0=TreeSpine.position ys 2 d /\forall j,j<d->z 37 j=TreeSpine.position ys 2 j
}.

Lemma marked_cost words:let n:=words/4 in let cs:=mark words in
 effort cs<=(n+1)*(TreeDriver.total n+10) /\time cs<=TreeDriver.total n+10.
Proof.
 intros n cs;set (fr:=FrameDriver.driver words Framing.claim);set (mv:=TreeMove.commands n);set (sv:=[save_body;save_domains n]).
 assert (C:cs=(fr++mv)++sv) by reflexivity.
 destruct (FrameDriver.driver_charge words Framing.claim) as [W T];fold n fr in W,T.
 destruct (move_budget n) as [E U];fold mv in E,U.
 destruct (append_charge (fr++mv) sv) as [W1 T1];destruct (append_charge fr mv) as [W2 T2].
 rewrite C,W1,T1,W2,T2;cbn [sv effort time save_body save_domains width lane_program budget expression_bound];unfold TreeDriver.total;split;nia.
Qed.
Lemma scope_charge n:effort (TreeScopeDriver.program n)<=(n+1)*scope_cost n /\time (TreeScopeDriver.program n)<=scope_cost n.
Proof.
 set (op:=Put n 34 TreeScopeDriver.check);destruct (operation_cost 320 op) as [W T];
 change (effort (TreeScopeDriver.prep n)<=n*per_lane) in W;change (time (TreeScopeDriver.prep n)<=per_lane) in T.
 destruct (reduction_cost n 34 32 33) as [E U];unfold TreeScopeDriver.program,scope_cost;
 destruct (append_charge (TreeScopeDriver.prep n) (conjunction n 34 32 33)) as [W1 T1];rewrite W1,T1;split;nia.
Qed.

Lemma scratch_size_records (ws:list nat) m:length (records (scratch_words ws m))=length (records ws).
Proof.
 unfold records;rewrite !length_map,!length_seq;unfold scratch_words;rewrite RAMScratchTape.size,Nat.mul_comm,Nat.div_mul by lia;reflexivity.
Qed.
Theorem from_words ws bits m:(forall i,m 0 i=array ws i)->let n:=length (records ws) in let cs:=program (length ws) bits in
 ready ws bits m (run cs m) /\Forall legal_stage (history cs m) /\effort cs<=work_bound n bits /\time cs<=time_bound n bits.
Proof.
 intros Raw n cs;set (xs:=records ws);fold xs in n;set (land:=mark (length ws));set (u:=run land m).
 set (ws':=scratch_words ws m);set (ys:=records ws');set (ar:=RAMCompactPreparation.program (4*n) bits);set (s:=run ar u).
 set (sc:=TreeScopeDriver.program n);set (z:=run sc s).
 assert (N:length ws/4=n) by (unfold n,xs,records;now rewrite length_map,length_seq).
 assert (NW:length ws'=4*n) by (unfold ws',scratch_words;rewrite RAMScratchTape.size,N;reflexivity).
 assert (NY:length ys=n) by (exact (scratch_size_records ws m)).
 assert (Raw':forall i,u 0 i=array ws' i) by (exact (mark_tape (length ws) m)).
 destruct (tree_landmarks ws m Raw) as [Frame [Height [Mark [L _]]]];fold xs n land u in Frame,Height,Mark,L.
 destruct (RAMCompactPreparation.from_words ws' bits u Raw') as [P [J [AW AT]]];
   fold ys in AW,AT;rewrite NW in P,J,AW,AT;rewrite NY in AW,AT;fold ar s in P,J,AW,AT.
 pose proof (tree_ports ws' bits u Raw') as AC;rewrite NW in AC;fold ar s in AC.
 assert (SI:TreeScopeDriver.inputs ys (s 38 0) s).
 { destruct (operands _ _ _ P) as [[T [E [G Count]]] H _ _ _];repeat split;auto. }
 destruct (scope_run ys (s 38 0) s SI) as [Scope [Q _]];rewrite NY in Scope,Q;fold sc z in Scope,Q.
 assert (CK:forall p,kept p->forall i,z p i=s p i) by apply scope_keeps.
 assert (C:cs=land++ar++sc) by (unfold cs,program;rewrite N;reflexivity).
 assert (Out:run cs m=z) by (rewrite C,!run_app;reflexivity).
 split.
 - rewrite Out;constructor.
   + eapply after_scope;[exact P|exact CK].
   + rewrite CK,AC by (unfold kept;lia);exact Frame.
   + rewrite CK,AC by (unfold kept;lia);exact Height.
   + rewrite (CK 38 ltac:(unfold kept;lia) 0);exact Scope.
   + intros q X;cbv zeta;destruct (Mark q X) as [Tape [Body Bindings]];unfold scratch_words;rewrite N;fold land u.
     split.
     * apply tape_exact;[rewrite words_count;f_equal;unfold n,xs;rewrite X,!emitted_size,scratch_size;reflexivity|exact Tape].
     * split;[rewrite CK,AC by (unfold kept;lia);exact Body|intros j I;rewrite CK,AC by (unfold kept;lia);apply Bindings,I].
 - split.
   + rewrite C,!history_app;fold u s;rewrite !Forall_app;tauto.
   + destruct (marked_cost (length ws)) as [LW LT];rewrite N in LW,LT;fold land in LW,LT;destruct (scope_charge n) as [SW ST];fold sc in SW,ST.
     destruct (append_charge land (ar++sc)) as [E1 T1];destruct (append_charge ar sc) as [E2 T2].
     rewrite C,E1,T1,E2,T2;unfold work_bound,time_bound;split;[clear -LW AW SW|clear -LT AT ST];lia.
Qed.
