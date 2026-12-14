From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RecordCodec FrameDriver PRAMProgram PRAMState PRAMScan PRAMInputBounds PRAMRectExact MachineRun
 TheoremFile ClosedTarget CompactViews CompactRefinement CompactMachine CompactScope CompactRecords RAMScopeFields RAMScopeLanes RAMFrameLanes RecordContents
 RecordRequests FileBindings RecordDecision RawIntervals OperandArena RAMEraseStorage RAMEraseArena RAMEraseInputs FileRankDriver
 RequestLayout RequestDecision RequestSources RequestMachine PRAMMatrixFile PRAMInputDecision RAMPathKernel
 PRAMNamedVerifier PRAMGated RAMCompactPreparation RAMPreparedFile.
Import ListNotations.
Local Opaque PRAMState.run.

Definition program words bits:=RAMCompactPreparation.program words bits++PRAMGated.program false (words/4).
Definition time_bound n bits:=RAMCompactPreparation.time_bound n bits+PRAMGated.time_bound false n.
Definition work_bound n bits:=RAMCompactPreparation.work_bound n bits+PRAMGated.work_bound false n.
Lemma on_active ws bits s (P:prepared ws bits s):Forall (fun w=>w<2^bits) ws->s 5 0=1->s 58 0=1->
 let xs:=records ws in let n:=length xs in let k:=RAMScopeLanes.count xs in let D:=file_indices xs k in let a:=data_for xs (RAMEraseStorage.value xs) in
 PRAMState.run (PRAMNamedVerifier.program false n) s 333 0=1<->RequestDecision.accepts xs k false (s 38 0) (s 36 0) (s 37) (test xs D a (fun i=>decode_rank (s 207 i))).
Proof.
 intros Fit Frame Scope xs n k D a;destruct (active_file ws bits s P Frame Scope) as [_ [f [Parse [Rep Sc]]]];fold xs in Parse,Rep,Sc.
 assert (Root:source_root false xs) by (exists f;exact Rep).
 assert (Fmt:format_input false xs f k (s 38 0) (PRAMMatrixFile.table xs f) s) by
  (split;[exact Sc|split;[exact (file_count _ _ Rep)|split;[reflexivity|exact (directory _ _ _ P)]]]).
 exact (proj1 (proj2 (proj2 (named_controller false xs f k bits (PRAMMatrixFile.table xs f) s Rep Root Fmt (payloads_fit ws bits Fit)
  (tables _ _ _ P) (operands _ _ _ P) (parent_values _ _ _ P))))).
Qed.
(** The checker accepts exactly aligned word tapes encoding checked files, including its response on every malformed tape. *)
Theorem from_words ws bits m:Forall (fun w=>w<2^bits) ws->(forall i,m 0 i=array ws i)->
 let n:=length (records ws) in let cs:=program (length ws) bits in let v:=PRAMState.run cs m 334 0 in
 Forall legal_stage (history cs m) /\(v=0 \/v=1) /\
 (v=1<->RecordCodec.aligned ws=true /\exists g (F:file g),CompactRecords.represents (records ws) (encode_file F) /\checked_file F) /\
 effort cs<=work_bound n bits /\time cs<=time_bound n bits.
Proof.
 intros Words Raw n cs v;set (pre:=RAMCompactPreparation.program (length ws) bits);set (s:=PRAMState.run pre m);
 set (tail:=PRAMGated.program false n);assert (N:length ws/4=n) by (unfold n,records;now rewrite length_map,length_seq);
 assert (C:cs=pre++tail) by (unfold cs,program;rewrite N;reflexivity).
 destruct (RAMCompactPreparation.from_words ws bits m Raw) as [P [L [W D]]];fold n pre s in P,L,W,D;
 destruct (gated false n s) as [L' [B [E [W' D']]]];fold tail in L',B,E,W',D';
 change (PRAMState.run tail s 334 0=1<->s 5 0=1 /\s 58 0=1 /\PRAMState.run (PRAMNamedVerifier.program false n) s 333 0=1) in E;
 unfold v;rewrite C,run_app,history_app;fold s;split;[apply Forall_app;auto|split;[exact B|split]].
 - rewrite E,<-(checks_exact ws bits s P (s 38 0) (s 36 0) (s 37));unfold all_checks;
   split;intros [F [S A]];split;[exact F|split;[exact S|]|exact F|split;[exact S|]];
   [apply (proj1 (on_active ws bits s P Words F S))|apply (proj2 (on_active ws bits s P Words F S))];exact A.
 - destruct (append_charge pre tail) as [X Y];rewrite X,Y;split;apply Nat.add_le_mono;assumption.
Qed.
