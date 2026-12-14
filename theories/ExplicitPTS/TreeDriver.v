From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RAMLayout RAMFrameLanes RecordCodec FrameDriver RAMForestDriver
 TreeEncoding TreeFramed TreeCount TreeScopeInput TreeRelocation TreeKeys TreeMove
 PRAMScan PRAMProgram PRAMState PRAMExpressions PRAMColumns PRAMKernels PRAMMatrix MachineRun.
Import ListNotations.

Lemma valid_stages n:Forall (safe_kernel 64) (word_stages n).
Proof.
  unfold word_stages,row_program,TreeKeys.header,moves;destruct n;repeat constructor.
Qed.
Lemma bounded_fan n:Forall (fun k=>fan k<=4*(n+1)) (word_stages n).
Proof. unfold word_stages,row_program,TreeKeys.header,moves;repeat (apply Forall_cons;[cbn [fan atrow count emit_field];lia|]);constructor. Qed.
Definition rate n:=duration (word_stages 1)+66*scan_depth n.
Lemma word_time n:duration (word_stages n)<=rate n.
Proof. destruct n;cbv beta iota zeta delta [rate duration word_stages row_program TreeKeys.header moves fold_right List.app
 ticks atrow emit_field weight formula size count_cell key_cell generated copied packed fieldno row displacement ordinal role
 first heightF PRAMMatrix.add sub mul eq lt cell lit choose];lia. Qed.
Lemma move_budget n:effort (TreeMove.commands n)<=4*(n+1)*rate n /\time (TreeMove.commands n)<=rate n.
Proof. destruct (kernel_bounds 64 _ _ (bounded_fan n)) as [W T];split;[eapply Nat.le_trans;[exact W|apply Nat.mul_le_mono_l,word_time]|eapply Nat.le_trans;[exact T|apply word_time]]. Qed.
Lemma words_result xs s:TreeMove.inputs xs s->let n:=length xs in let cs:=TreeMove.commands n in let z:=run cs s in
 Forall legal_stage (history cs s) /\ z 39 0=s 5 0 /\z 38 0=depth xs /\
 forall q,xs=emit 0 (original q) [] ->forall i,z 0 i=array (RecordCodec.encode (emit 0 (scratch q) [])) i.
Proof.
 intros M n cs z;destruct (kernels_run 64 (word_stages n) s s (valid_stages n) (fun _ _ _=>eq_refl)) as [L V];fold cs z in L,V.
 set (w:=semantics (row_program n) s);set (u:=step (atrow 1 39 (load 5 (lit 0))) w).
 assert (K:semantics (word_stages n) s=step (atrow (4*n) 0 packed) u) by (unfold word_stages;rewrite steps_app;reflexivity).
 rewrite K in V;destruct (moved xs s M) as [Cells [D Frame]];fold n w in Cells,D,Frame.
 split;[exact L|];split;[rewrite (V 39 ltac:(lia)),at_other by lia;unfold u;rewrite at_self by lia;exact Frame|].
 split;[rewrite (V 38 ltac:(lia)),at_other by lia;unfold u;rewrite at_other by lia;exact D|].
 intros q X i;set (ys:=emit 0 (scratch q) []);assert (N:length ys=n) by (unfold ys,n;rewrite X,!emitted_size,scratch_size;reflexivity).
 rewrite (V 0 ltac:(lia));destruct (Nat.lt_ge_cases i (4*n)) as [I|I].
 - rewrite at_self by exact I;apply (output_word ys u n i N I);intros f j J.
   unfold u;rewrite at_other by (destruct f;discriminate);rewrite Cells by auto;rewrite X,context_count;apply f_equal;apply scratch_rows;now rewrite <-X.
 - change ((if i<?4*n then value u i packed else 0)=array (RecordCodec.encode ys) i);unfold array;
   rewrite (proj2 (Nat.ltb_ge _ _) I),nth_overflow by (rewrite words_count,N;lia);reflexivity.
Qed.
Definition from_words n:=FrameDriver.driver n claim++TreeMove.commands (n/4).
Definition total n:=FrameDriver.per_record+16*scan_depth n+4*rate n.
Theorem tree_move_program ws m:(forall i,m 0 i=array ws i)->
 let xs:=records ws in let n:=length xs in let cs:=from_words (length ws) in let z:=run cs m in
 z 39 0=Nat.b2n (aligned ws && framed claim xs) /\ z 38 0=depth xs /\
 (forall q,xs=emit 0 (original q) []->forall i,z 0 i=array (RecordCodec.encode (emit 0 (scratch q) [])) i) /\
 Forall legal_stage (history cs m) /\work (history cs m)<=(n+1)*total n /\span (history cs m)<=total n.
Proof.
 intros Input xs n cs z;assert (N:length ws/4=n) by (unfold n,xs,records;now rewrite length_map,length_seq).
 set (frame:=FrameDriver.driver (length ws) claim);set (u:=run frame m).
 destruct (frame_from_words ws m claim Input) as [Frame [L [W T]]];fold xs frame u in Frame,L,W,T;rewrite N in W,T.
 destruct (framed_inputs ws m claim Input) as [Tags [Ends Args]];fold xs frame u in Tags,Ends,Args.
 assert (M:TreeMove.inputs xs u).
 { intros [] j;unfold TreeMove.port,TreeMove.read;rewrite ?Tags,?Args,?Ends;unfold tags,args,ends;
   destruct (nth_error xs j) as [[[t|] e]|];reflexivity. }
 destruct (words_result xs u M) as [K [F [D A]]];fold n in K,F,D,A.
 unfold z,cs,from_words;rewrite run_app,history_app,N;fold frame u;split;[congruence|split;[exact D|split;[exact A|]]].
 split;[apply Forall_app;split;assumption|];rewrite work_app,span_app;pose proof (charged (TreeMove.commands n) u);pose proof (move_budget n);unfold total;split;nia.
Qed.
