From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RAMFrameLanes RAMErasePacking RAMEraseStorage RAMEraseScan RAMEraseGather
 RAMEraseColumns RAMErasePointers RAMEraseProgram PRAMScan PRAMProgram PRAMState MachineRun FrameDriver RankCost
 GroupMachine RadixMachine RangeMachine.
Import ListNotations.
Definition rate xs:=500*(rounds xs+2)*(scan_depth (capacity xs)+2).
Lemma stage_budget xs k:5<=k<30 ->let cs:=recipe xs k in time cs<=rate xs /\
 Forall (fun c=>width c<=lanes_out xs) cs.
Proof.
 intros K cs;assert (I:In k (seq 5 25)) by (apply in_seq;lia);pose proof (RAMEraseProgram.cap_large xs) as N.
 set (h:=rounds xs);set (cap:=capacity xs);assert (X:lanes_out xs=S (2*cap)) by reflexivity.
 assert (B:120<=rate xs /\40*S h+30<=rate xs /\12+h<=rate xs /\40+16*scan_depth cap<=rate xs /\ 10+(h+h)*(40+16*scan_depth cap)<=rate xs)
   by (unfold rate;fold h cap;repeat split;nia).
 cbn in I;repeat (destruct I as [I|I];[subst k;clear K;shelve|]);contradiction.
 Unshelve.
 all: cbv zeta in *.
 all: try solve [split;[cbn [cs recipe time padding boundary_command safe_cmd acc_cmd diff_cmd extent_cmd addr_cmd select_cmd reorder record_cmd
  lane_program packet_expr encode_token primary negE andE tag_is term_bit beforeE budget expression_bound plusE eqE ltE minusE Nat.add Nat.max];
  fold cap h;lia|constructor;[cbn [cs recipe padding boundary_command safe_cmd acc_cmd diff_cmd extent_cmd addr_cmd select_cmd reorder record_cmd width];fold cap;lia|constructor]]].
 { set (s:=sorting cap 6 30 (h+h));pose proof (pass_time cap 6 30 (h+h));fold s in H.
   split;[change (budget (lane_program (tag_bank cap 5 6))+time s<=rate xs);cbn [tag_bank lane_program budget expression_bound plusE];lia|].
   constructor;[change (cap<=lanes_out xs);lia|apply sorted_width;change (cap<=lanes_out xs);lia].
 }
 { split;[change (budget (original_code h)+0<=rate xs);cbn [original_code budget expression_bound minusE];rewrite quotient_budget;cbn [expression_bound];lia|].
   constructor;[change (2^h<=lanes_out xs);change (2^h) with cap;lia|constructor].
 }
 { pose proof (scan_charge cap 8 (scan_depth cap)) as [_ T];split.
   + change (budget (width_code (length xs))+time (scan_commands cap 8 (scan_depth cap))<=rate xs);cbn [width_code budget expression_bound eqE ltE Nat.add Nat.max];lia.
   + constructor;[change (cap<=lanes_out xs);lia|apply scan_width;change (cap<=lanes_out xs);lia].
 }
 all: pose proof (search_cost (S h)) as Search;split;
  [cbn [cs recipe time bounds gather_slot lane_program budget expression_bound plusE];fold cap h;lia
  |constructor;[cbn [cs recipe bounds gather_slot width];fold cap;lia|constructor]].
Qed.
Lemma many_budget xs js:Forall (fun k=>5<=k<30) js ->let cs:=flat_map (recipe xs) js in
 time cs<=length js*rate xs /\Forall (fun c=>width c<=lanes_out xs) cs.
Proof.
 intros H;induction H as [|k ks K Ks IH];cbn zeta.
 - split;[apply Nat.le_refl|apply Forall_nil].
 - destruct (stage_budget xs k K) as [T F];destruct IH as [U G];cbn [flat_map length];rewrite (proj2 (append_charge _ _)).
   split;[cbn [Nat.mul];lia|apply Forall_app;split;assumption].
Qed.
Theorem erasure_charge xs:effort (build xs)<=lanes_out xs*(25*rate xs) /\time (build xs)<=25*rate xs.
Proof.
 destruct (many_budget xs (seq 5 25) ltac:(apply Forall_forall;intros i I;apply in_seq in I;lia)) as [T F];
 rewrite length_seq in T;split;[eapply Nat.le_trans;[apply bounded_width,F|apply Nat.mul_le_mono_l,T]|exact T].
Qed.
