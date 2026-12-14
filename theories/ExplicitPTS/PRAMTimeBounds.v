From Stdlib Require Import Arith.PeanoNat List Bool Lia setoid_ring.ArithRing.
From PTSrk.ExplicitPTS Require Import PRAMScan PRAMProgram PRAMState MachineRun RequestLayout RequestMachine PRAMControllerRun PRAMControllerRate
 PRAMFleetDriver PRAMNamedBanks PRAMFinalGate PRAMGated RAMCompactPreparation RAMPreparedRates PRAMCompactMachine FrameDriver RecordCodec.

Definition rate mode:=RequestMachine.budget mode+4*controller_fee mode+PRAMFinalGate.cost mode.
Lemma next_depth n:scan_depth (n+1)<=scan_depth n+2.
Proof. set (h:=scan_depth n);assert (H:n<=2^h) by apply covers;
 assert (Q:n+1<=2^(S h)) by (rewrite Nat.pow_succ_r';pose proof (Nat.pow_nonzero 2 h ltac:(lia));lia).
 pose proof (Nat.log2_le_mono _ _ Q) as B;rewrite Nat.log2_pow2 in B by lia;unfold scan_depth at 1;lia. Qed.
Lemma checker_rate mode n:let l:=scan_depth n+5 in let M:=48*(n+1)*width_factor mode n in
 PRAMGated.time_bound mode n<=rate mode*l /\PRAMGated.work_bound mode n<=M*(rate mode*l).
Proof.
 intros l M;pose proof (next_depth n) as D;assert (One:1<=l) by (unfold l;lia).
 assert (Cost:PRAMFleetDriver.cost mode n<=4*controller_fee mode*l).
 { unfold PRAMFleetDriver.cost;rewrite (Nat.mul_comm 4 (controller_fee mode));
   replace (controller_fee mode*4*l) with (controller_fee mode*(4*l)) by apply Nat.mul_assoc;
   apply Nat.mul_le_mono_l;unfold l;lia. }
 assert (T:PRAMGated.time_bound mode n<=rate mode*l).
 { unfold PRAMGated.time_bound,PRAMNamedBanks.time_bound,rate;rewrite !Nat.mul_add_distr_r;
   apply Nat.add_le_mono;[apply Nat.add_le_mono;[|exact Cost]|];
   rewrite <-Nat.mul_1_r at 1;apply Nat.mul_le_mono_l,One. }
 split;[exact T|].
 assert (Factor:1<=width_factor mode n) by (destruct mode;cbn [width_factor];lia).
 assert (Wide:48*(n+1)<=M) by (unfold M;rewrite <-Nat.mul_1_r at 1;apply Nat.mul_le_mono_l;exact Factor).
 assert (Q:RequestLayout.lanes mode n<=M) by (destruct mode;cbn [RequestLayout.lanes];lia).
 eapply Nat.le_trans;[|apply Nat.mul_le_mono_l,T];unfold PRAMGated.time_bound,PRAMGated.work_bound,PRAMNamedBanks.work_bound,PRAMNamedBanks.time_bound;
 fold M;rewrite !Nat.mul_add_distr_l;apply Nat.add_le_mono;[apply Nat.add_le_mono;[apply Nat.mul_le_mono_r,Q|reflexivity]|];
 rewrite <-Nat.mul_1_l at 1;apply Nat.mul_le_mono_r;lia.
Qed.
Definition file_coefficient c:=9*RAMPreparedRates.coefficient c+48*rate false.
Theorem file_rate n bits c:4+bits<=c*(scan_depth n+5)->let l:=scan_depth n+5 in let M:=(n+1)*S(Nat.sqrt n) in
 PRAMCompactMachine.time_bound n bits<=file_coefficient c*l^3 /\PRAMCompactMachine.work_bound n bits<=M*(file_coefficient c*l^4).
Proof.
 intros Word l M;destruct (budget_rates n bits c Word) as [PT PW];fold l in PT,PW;
 destruct (checker_rate false n) as [CT CW];fold l in CT,CW;cbn [width_factor] in CW;
 assert (One:1<=l) by (unfold l;lia).
 assert (P3:l<=l^3) by (clear -One;cbn [Nat.pow];nia).
 assert (P4:l<=l^4) by (eapply Nat.le_trans;[exact P3|apply Nat.pow_le_mono_r;lia]).
 set (u:=RAMPreparedRates.coefficient c);set (v:=rate false);fold u v in PT,PW,CT,CW.
 assert (N:n+1<=M) by (unfold M;rewrite <-Nat.mul_1_r at 1;apply Nat.mul_le_mono_l;lia).
 unfold PRAMCompactMachine.time_bound,PRAMCompactMachine.work_bound,file_coefficient;fold u v;rewrite !Nat.mul_add_distr_r,Nat.mul_add_distr_l;split;apply Nat.add_le_mono.
 - eapply Nat.le_trans;[exact PT|apply Nat.mul_le_mono_r;lia].
 - eapply Nat.le_trans;[exact CT|apply Nat.mul_le_mono;lia].
 - eapply Nat.le_trans;[exact PW|];replace (9*(n+1)*u*l^4) with ((n+1)*(9*u*l^4)) by ring;apply Nat.mul_le_mono_r,N.
 - eapply Nat.le_trans;[exact CW|];replace (48*(n+1)*S(Nat.sqrt n)*(v*l)) with (M*(48*v*l)) by (unfold M;ring).
   apply Nat.mul_le_mono_l,Nat.mul_le_mono_l,P4.
Qed.
