From Stdlib Require Import Arith.PeanoNat Lia setoid_ring.ArithRing.
From PTSrk.ExplicitPTS Require Import TreeDriver TreeMove TreeScopeDriver FrameDriver PRAMScan PRAMKernels
 RAMCompactPreparation RAMPreparedRates RAMPreparedTree.

Definition overhead:=FrameDriver.per_record+4*duration (word_stages 1)+TreeScopeDriver.per_lane+400.
Definition coefficient c:=overhead+RAMPreparedRates.coefficient c.
Lemma fixed_rates n:let l:=scan_depth n+5 in TreeDriver.total n+10+scope_cost n<=overhead*l^3.
Proof.
 intros l;set (h:=scan_depth n);assert (L:1<=l /\ h<=l) by (unfold l;fold h;lia).
 assert (B:l<=l^3) by (clear -L;cbn [Nat.pow];nia).
 set (c:=FrameDriver.per_record+4*duration (word_stages 1)+TreeScopeDriver.per_lane).
 change (overhead) with (c+400);rewrite Nat.mul_add_distr_r.
 assert (C:c*1<=c*l^3) by (apply Nat.mul_le_mono_l;lia).
 unfold TreeDriver.total,TreeDriver.rate,scope_cost;fold h.
 assert (D:FrameDriver.per_record+16*h+4*(duration (word_stages 1)+66*h)+10+(per_lane+32*(h+2))=c+(16+4*66+32)*h+74)
  by (unfold c;ring).
 rewrite D;clear -C B L;lia.
Qed.
Theorem budget_rates n bits c:4+bits<=c*(scan_depth n+5)->let l:=scan_depth n+5 in
 RAMPreparedTree.time_bound n bits<=coefficient c*l^3 /\RAMPreparedTree.work_bound n bits<=9*(n+1)*coefficient c*l^4.
Proof.
 intros W l;destruct (RAMPreparedRates.budget_rates n bits c W) as [T E];fold l in T,E;
 pose proof (fixed_rates n) as F;fold l in F.
 split.
 - unfold RAMPreparedTree.time_bound,coefficient;rewrite (Nat.mul_add_distr_r overhead (RAMPreparedRates.coefficient c)).
   replace (TreeDriver.total n+10+RAMCompactPreparation.time_bound n bits+scope_cost n) with
    ((TreeDriver.total n+10+scope_cost n)+RAMCompactPreparation.time_bound n bits) by ring.
   apply Nat.add_le_mono;assumption.
 - assert (L:1<=l) by (unfold l;lia).
   assert (B:overhead*l^3<=overhead*l^4) by (apply Nat.mul_le_mono_l;clear -L;cbn [Nat.pow];nia).
   assert (H:(n+1)*(TreeDriver.total n+10+scope_cost n)<=9*(n+1)*(overhead*l^4)) by
    (apply Nat.mul_le_mono;[lia|eapply Nat.le_trans;[exact F|exact B]]).
   unfold RAMPreparedTree.work_bound,coefficient.
   replace ((n+1)*(TreeDriver.total n+10)+RAMCompactPreparation.work_bound n bits+(n+1)*scope_cost n)
     with ((n+1)*(TreeDriver.total n+10+scope_cost n)+RAMCompactPreparation.work_bound n bits) by ring.
   replace (9*(n+1)*(overhead+RAMPreparedRates.coefficient c)*l^4)
     with (9*(n+1)*(overhead*l^4)+9*(n+1)*RAMPreparedRates.coefficient c*l^4) by ring.
   apply Nat.add_le_mono;assumption.
Qed.
