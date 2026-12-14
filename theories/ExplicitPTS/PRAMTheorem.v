From Stdlib Require Import Arith.PeanoNat List Bool Lia setoid_ring.ArithRing.
From PTSrk.ExplicitPTS Require Import Framing RAMScope RecordCodec TheoremFile Judgment Paths CompactRecords CompactRefinement
 PRAMProgram PRAMState PRAMScan PRAMControllerRate PRAMTimeBounds PRAMGated MachineRun RAMPreparedTree RAMPreparedTreeRates PRAMCompactMachine PRAMTreeMachine.

Definition program (tree:bool) words bits:=if tree then PRAMTreeMachine.program words bits else PRAMCompactMachine.program words bits.
Definition accepts (tree:bool) ws:=RecordCodec.aligned ws=true /\
 if tree then exists g (G:Judgment.context g) e T,RAMScope.represents (records ws) (sequent G e T) /\Judgment.judgment G e T
 else exists g (F:TheoremFile.file g),CompactRecords.represents (records ws) (encode_file F) /\TheoremFile.checked_file F.
Definition tree_coefficient c:=9*RAMPreparedTreeRates.coefficient c+48*PRAMTimeBounds.rate true.
Lemma tree_rate n bits c:4+bits<=c*(scan_depth n+5)->let l:=scan_depth n+5 in
 PRAMTreeMachine.time_bound n bits<=tree_coefficient c*l^3 /\PRAMTreeMachine.work_bound n bits<=(n+1)*(tree_coefficient c*l^4).
Proof.
 intros Width l;destruct (RAMPreparedTreeRates.budget_rates n bits c Width) as [PT PW];fold l in PT,PW;
 destruct (checker_rate true n) as [CT CW];fold l in CT,CW;cbn [width_factor] in CW;rewrite Nat.mul_1_r in CW;
 assert (One:1<=l) by (unfold l;lia).
 assert (P3:l<=l^3) by (clear -One;cbn [Nat.pow];nia).
 assert (P4:l<=l^4) by (eapply Nat.le_trans;[exact P3|apply Nat.pow_le_mono_r;lia]).
 set (u:=RAMPreparedTreeRates.coefficient c);set (v:=PRAMTimeBounds.rate true);fold u v in PT,PW,CT,CW.
 unfold PRAMTreeMachine.time_bound,PRAMTreeMachine.work_bound,tree_coefficient;fold u v;set (N:=n+1);fold N in PW,CW;rewrite !Nat.mul_add_distr_r,Nat.mul_add_distr_l;split;apply Nat.add_le_mono.
 - eapply Nat.le_trans;[exact PT|apply Nat.mul_le_mono_r;lia].
 - eapply Nat.le_trans;[exact CT|apply Nat.mul_le_mono;lia].
 - eapply Nat.le_trans;[exact PW|apply Nat.eq_le_incl;ring].
 - eapply Nat.le_trans;[exact CW|];replace (48*N*(v*l)) with (N*(48*v*l)) by ring;apply Nat.mul_le_mono_l,Nat.mul_le_mono_l,P4.
Qed.
Definition coefficient (tree:bool) c:=if tree then tree_coefficient c else file_coefficient c.
(** The public input is a raw word bank. All lanes and commands are determined by the sizes and the certificate format. *)
Theorem parallel_verification tree ws bits c m:let n:=length (records ws) in let l:=scan_depth n+5 in
 Forall (fun w=>w<2^bits) ws->(forall i,m 0 i=array ws i)->4+bits<=c*l->
 let cs:=program tree (length ws) bits in let tr:=PRAMState.history cs m in let v:=PRAMState.run cs m 334 0 in
 Forall legal_stage tr /\(v=0 \/v=1) /\(v=1<->accepts tree ws) /\
 work tr<=(n+1)*width_factor tree n*(coefficient tree c*l^4) /\span tr<=coefficient tree c*l^3.
Proof.
 intros n l Fit Bank Width cs tr v;pose proof (charged cs m) as [Bill Delay];fold tr in Bill,Delay;destruct tree.
 - destruct (PRAMTreeMachine.from_words ws bits m Fit Bank) as [L [B [V [W T]]]];fold n cs tr v in L,B,V,W,T;
   destruct (tree_rate n bits c Width) as [A H];fold l in A,H;
   split;[exact L|split;[exact B|split;[exact V|split]]];cbn [coefficient width_factor];rewrite ?Nat.mul_1_r;
   [exact (Nat.le_trans _ _ _ Bill (Nat.le_trans _ _ _ W H))|exact (Nat.le_trans _ _ _ Delay (Nat.le_trans _ _ _ T A))].
 - destruct (PRAMCompactMachine.from_words ws bits m Fit Bank) as [L [B [V [W T]]]];fold n cs tr v in L,B,V,W,T;
   destruct (file_rate n bits c Width) as [A H];fold l in A,H;
   split;[exact L|split;[exact B|split;[exact V|split]]];
   [exact (Nat.le_trans _ _ _ Bill (Nat.le_trans _ _ _ W H))|exact (Nat.le_trans _ _ _ Delay (Nat.le_trans _ _ _ T A))].
Qed.
