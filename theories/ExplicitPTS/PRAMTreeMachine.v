From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RAMInput RAMCode RAMScope RAMLayout RAMPlacement RAMFileLayout RAMFrameLanes RAMScopeFields RAMScopeLanes
 Paths Judgment CompactMachine CompactScope CompactRecords RecordContents RecordRequests RecordDecision FileBindings FileRankDriver RawIntervals OperandArena
 RAMEraseStorage PRAMInputBounds PRAMRectExact RAMPathKernel PRAMInputDecision
 TreePlan TreeSpine TreeEncoding TreeScopeInput TreeFramed TreeScopeBanks TreeCount TreeRequestWords RequestLayout RequestDecision
 PRAMScan PRAMProgram PRAMState RecordCodec FrameDriver PRAMNamedVerifier RAMCompactPreparation RAMPreparedFile RAMScratchTape RAMPreparedTree
 PRAMTreeEncoding PRAMTreeActive PRAMGated MachineRun.
Import ListNotations.
Local Opaque PRAMState.run.

Definition program words bits:=RAMPreparedTree.program words bits++PRAMGated.program true (words/4).
Definition time_bound n bits:=RAMPreparedTree.time_bound n bits+PRAMGated.time_bound true n.
Definition work_bound n bits:=RAMPreparedTree.work_bound n bits+PRAMGated.work_bound true n.
Lemma on_represented ws bits m s (P:ready ws bits m s) {g} (G:Judgment.context g) e T:
 Forall (fun w=>w<2^bits) ws->RAMScope.represents (records ws) (sequent G e T)->s 33 0=1 /\
 (PRAMState.run (PRAMNamedVerifier.program true (length (records ws))) s 333 0=1<->Judgment.judgment G e T).
Proof.
 intros Width Rep;set (Q:=sequent G e T);set (q:=local_claim Q);set (ys:=emit 0 (scratch q) []);set (h:=length (forward (declarations q)));
 pose proof (claim_rows _ Q Rep) as Orig;fold q in Orig.
 destruct (relocation _ _ _ _ P q Orig) as [Tape [Body Spine]];fold ys h in Tape,Body,Spine.
 assert (Rows:records (scratch_words ws m)=ys) by (rewrite Tape;apply record_roundtrip).
 assert (Len:length (records ws)=length ys) by (rewrite <-(scratch_size_records ws m),Rows;reflexivity).
 pose proof (context_height _ _ _ _ P) as H;rewrite Orig,context_count in H;fold h in H.
 pose proof (local_scope Q) as Flag;fold q ys h in Flag.
 assert (Fit:inputs_fit bits ys) by (apply (scratch_width q bits);rewrite <-Orig;apply payloads_fit,Width).
 split;[apply (proj2 (scope_bit _ _ _ _ P));now rewrite Rows,H|rewrite Len];
 exact (from_scratch G e T _ bits s (file_image _ _ _ _ P) Rows Fit Flag H Body Spine).
Qed.
Lemma active_claim ws bits m s (P:ready ws bits m s):s 39 0=1->s 33 0=1->
 RecordCodec.aligned ws=true /\exists Q,RAMScope.represents (records ws) Q.
Proof.
 rewrite (format_bit _ _ _ _ P);destruct (RecordCodec.aligned ws) eqn:A;cbn [andb];[|discriminate];
 destruct (framed Framing.claim (records ws)) eqn:F;cbn [Nat.b2n];[|discriminate];intros _ S;split;[reflexivity|].
 destruct (framed_claim _ F) as [q [Lex Orig]];apply (claim_from_scope _ q F Lex Orig).
 destruct (relocation _ _ _ _ P q Orig) as [Tape _];pose proof (proj1 (scope_bit _ _ _ _ P) S) as V;
 rewrite Tape,(proj2 (record_roundtrip _)),(context_height _ _ _ _ P),Orig,context_count in V;exact V.
Qed.
Theorem from_words ws bits m:Forall (fun w=>w<2^bits) ws->(forall i,m 0 i=array ws i)->
 let n:=length (records ws) in let cs:=program (length ws) bits in let v:=PRAMState.run cs m 334 0 in
 Forall legal_stage (history cs m) /\(v=0 \/v=1) /\
 (v=1<->RecordCodec.aligned ws=true /\exists g (G:Judgment.context g) e T,RAMScope.represents (records ws) (sequent G e T) /\Judgment.judgment G e T) /\
 effort cs<=work_bound n bits /\time cs<=time_bound n bits.
Proof.
 intros Words Raw n cs v;set (pre:=RAMPreparedTree.program (length ws) bits);set (s:=PRAMState.run pre m);
 set (tail:=PRAMGated.program true n);assert (N:length ws/4=n) by (unfold n,records;now rewrite length_map,length_seq);
 assert (C:cs=pre++tail) by (unfold cs,program;rewrite N;reflexivity).
 destruct (RAMPreparedTree.from_words ws bits m Raw) as [P [L [W D]]];fold n pre s in P,L,W,D;
 destruct (gated true n s) as [L' [B [E [W' D']]]];fold tail in L',B,E,W',D';
 change (PRAMState.run tail s 334 0=1<->s 39 0=1 /\s 33 0=1 /\PRAMState.run (PRAMNamedVerifier.program true n) s 333 0=1) in E;
 unfold v;rewrite C,run_app,history_app;fold s;split;[apply Forall_app;auto|split;[exact B|split]].
 - rewrite E;split.
   + intros [F [S Bit]];destruct (active_claim ws bits m s P F S) as [A [[g G e T] Rep]];
     split;[exact A|exists g,G,e,T;split;[exact Rep|apply (proj1 (proj2 (on_represented _ _ _ _ P G e T Words Rep)));exact Bit]].
   + intros [A [g [G [e [T [Rep J]]]]]];destruct (on_represented _ _ _ _ P G e T Words Rep) as [Sc Bit];
     assert (Fr:framed Framing.claim (records ws)=true) by (apply framing_exact,Rep);
     split;[rewrite (format_bit _ _ _ _ P),A,Fr;reflexivity|split;[exact Sc|apply Bit,J]].
 - destruct (append_charge pre tail) as [X Y];rewrite X,Y;split;apply Nat.add_le_mono;assumption.
Qed.
