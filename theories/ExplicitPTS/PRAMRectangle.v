From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import PRAMScan PRAMProgram PRAMState MachineRun PRAMColumns PRAMExpressions PRAMKernels
 PRAMMatrix PRAMRagged PRAMPieces PRAMFirst PRAMProbeLevels PRAMCandidate PRAMExpand PRAMChecks PRAMRetain.
Import ListNotations.

Definition compare_rows q cap n:=packing q cap++pieces cap++holes q cap++seed q++levels q (scan_depth n)++
 scope_result q n::expansions cap++finish q cap n.
Definition row_run q cap n:=command_list 340 (compare_rows q cap n).
Lemma safe_mono x y e:x<=y->safe x e->safe y e.
Proof. intros B;induction e;cbn [safe];intuition lia. Qed.
Lemma banks_mono x y k:x<=y->safe_kernel x k->safe_kernel y k.
Proof. intros B;destruct k as [op| |];cbn [safe_kernel];unfold allowed;intuition eauto using safe_mono with arith. Qed.
Lemma raise_ports a b ks:a<=b->Forall (safe_kernel a) ks->Forall (safe_kernel b) ks.
Proof. intros H X;induction X;constructor;auto;exact (banks_mono a b x H H0). Qed.

Ltac fixed_list:=repeat match goal with
 | |- Forall _ []=>constructor
 | |- Forall _ (_::_)=>constructor
 end.
Ltac pay_ports:=cbv beta iota zeta delta [safe_kernel allowed safe count port formula atrow cell lit add eq sub lt mul choose
 left_min right_min start displacement bit_for_slot eq_ranges saved_name token_at width_form];intuition lia.
Lemma ready q cap n:Forall (safe_kernel 340) (compare_rows q cap n).
Proof.
 unfold compare_rows;repeat rewrite Forall_app;repeat split.
 - apply (raise_ports 280);[lia|apply packing_safe].
 - apply (raise_ports 280);[lia|apply pieces_safe].
 - apply (raise_ports 280);[lia|apply holes_safe].
 - unfold seed;fixed_list;pay_ports.
 - apply levels_bounds.
 - constructor;[unfold scope_result;pay_ports|];apply Forall_app;split;[unfold expansions|unfold finish];fixed_list;pay_ports.
Qed.
Lemma fan_bound q cap n:Forall (fun k=>fan k<=q+cap) (compare_rows q cap n).
Proof.
 unfold compare_rows;repeat rewrite Forall_app;repeat split.
 - unfold packing;fixed_list;cbn [atrow fan count];lia.
 - unfold pieces;fixed_list;cbn [atrow fan count];lia.
 - unfold holes;fixed_list;cbn [atrow fan count];lia.
 - unfold seed;fixed_list;cbn [atrow fan count];lia.
 - pose proof (proj1 (proj2 (levels_bounds q (scan_depth n)))) as K;apply Forall_forall;intros k I;apply Forall_forall with (x:=k) in K;auto;lia.
 - constructor;[unfold scope_result;cbn [atrow fan count];lia|];apply Forall_app;split;[unfold expansions|unfold finish];fixed_list;cbn [atrow fan count];lia.
Qed.
Definition fixed_cost q cap n:=
 duration (seed q)+ticks (scope_result q n)+duration (expansions cap)+duration (finish q cap n).
Lemma constant_kernels q cap n:fixed_cost q cap n<=
  16*scan_depth cap+16*scan_depth cap+3000*10.
Proof.
 unfold fixed_cost,seed,scope_result,expansions,finish;cbv beta iota zeta delta [duration fold_right ticks weight formula atrow size cell lit add eq sub lt mul choose
   left_min right_min start displacement bit_for_slot eq_ranges saved_name token_at width_form];lia.
Qed.
Theorem rectangular_run q cap n s:let cs:=row_run q cap n in let big:=q+cap+n in let rate:=(4000*10)*(scan_depth big+1) in
 Forall legal_stage (history cs s) /\below 340 (run cs s) (semantics (compare_rows q cap n) s) /\
 effort cs<=(q+cap)*rate /\time cs<=rate.
Proof.
 intros cs big rate;destruct (kernels_run 340 _ s s (ready q cap n) ltac:(intros p P i;reflexivity)) as [G E];split;[exact G|];split;[exact E|].
 destruct (kernel_bounds 340 _ _ (fan_bound q cap n)) as [W T];fold cs in W,T.
 assert (D:duration (compare_rows q cap n)<=rate).
 { unfold compare_rows;rewrite !duration_cat;change (duration (scope_result q n::expansions cap++finish q cap n)) with
     (ticks (scope_result q n)+duration (expansions cap++finish q cap n));rewrite duration_cat.
   pose proof (packing_ticks q cap);pose proof (holes_ticks q cap);pose proof (pieces_ticks cap);destruct (levels_bounds q (scan_depth n)) as [_ [_ K]];
   pose proof (constant_kernels q cap n);unfold fixed_cost in H2;unfold rate,big;
   pose proof (PRAMTables.scan_depth_mono q (q+cap+n) ltac:(lia));
   pose proof (PRAMTables.scan_depth_mono cap (q+cap+n) ltac:(lia));
   pose proof (PRAMTables.scan_depth_mono n (q+cap+n) ltac:(lia));lia. }
 split;[eapply Nat.le_trans;[exact W|apply Nat.mul_le_mono_l;exact D]|exact (Nat.le_trans _ _ _ T D)].
Qed.
