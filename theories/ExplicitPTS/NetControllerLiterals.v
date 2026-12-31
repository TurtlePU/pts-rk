From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetGain NetFleetWidth NetControllerScale PRAMScan PRAMProgram PRAMState PRAMExpressions PRAMColumns PRAMKernels PRAMTables PRAMMatrix PRAMMatrixFile PRAMRectPhysical PRAMRagged PRAMPieces PRAMProbeLevels PRAMFirst PRAMCandidate PRAMExpand PRAMChecks PRAMWords PRAMRangePort PRAMAtomic PRAMDescriptors PRAMOpenOwners PRAMOpenEmit PRAMOpenResult PRAMRectangle PRAMCache PRAMOrdinary PRAMStepCells PRAMController PRAMControllerBounds.
Import ListNotations.
Definition immediate_limit M:=M+2^scan_depth M+100.
Definition bounded_literals M:=Forall(fun k=>literal_ceiling k<=immediate_limit M).
Lemma scan_literal M n p:n<=M->literal_ceiling(summed n p)<=immediate_limit M.
Proof. intro N;unfold literal_ceiling,immediate_limit;pose proof(scan_depth_mono n M N);assert(2^scan_depth n<=2^scan_depth M)by(apply Nat.pow_le_mono_r;lia);lia. Qed.
Lemma lookup_literal M q n key sorted dst:n<=M->literal_ceiling(searched q n key sorted dst)<=immediate_limit M.
Proof. intro N;unfold literal_ceiling,immediate_limit;lia. Qed.
Lemma levels_literals M q h:h<=scan_depth M->bounded_literals M(levels q h).
Proof. induction h;intro H.
 - cbn [levels];repeat apply Forall_cons;first [apply Forall_nil|change(0<=immediate_limit M);lia|change(1<=immediate_limit M);unfold immediate_limit;lia].
 - cbn [levels];apply Forall_app;split;[apply IHh;lia|].
   assert(P:2^S h<=2^scan_depth M)by(apply Nat.pow_le_mono_r;lia).
   assert(B:S h<=2^scan_depth M)by(eapply Nat.le_trans;[|exact P];pose proof(Nat.pow_gt_lin_r 2 (S h) ltac:(lia));lia).
   unfold level_step;repeat apply Forall_cons;first [apply Forall_nil|cbv beta iota zeta delta [literal_ceiling immediate_max atrow formula lt cell lit choose];
     repeat apply Nat.max_lub;unfold immediate_limit;lia]. Qed.
Ltac literal_leaf:=
 first [apply scan_literal;lia|apply lookup_literal;lia|
 lazymatch goal with |-literal_ceiling ?k<=immediate_limit ?m=>
 let t:=eval cbv beta iota zeta delta -[Nat.max Nat.add Nat.mul Nat.sub Nat.pow Nat.div Nat.sqrt Nat.log2 Nat.pred PRAMMatrix.shift PRAMMatrix.stride PRAMMatrix.row_count PRAMScan.scan_depth] in (literal_ceiling k) in
 tryif multimatch goal with v:nat|-_=>lazymatch t with context[v]=>idtac end end
 then (change(t<=immediate_limit m);repeat apply Nat.max_lub;unfold immediate_limit;lia)
 else (let num:=eval vm_compute in t in change(num<=immediate_limit m);unfold immediate_limit;lia) end].
Ltac fixed_literals:=repeat (apply Forall_cons;[literal_leaf|]);apply Forall_nil.
Lemma rectangle_literals M q cap n:q<=M->cap<=M->n<=M->bounded_literals M(compare_rows q cap n).
Proof. intros Q C N;unfold compare_rows;repeat (apply Forall_app;split;[first [apply levels_literals,scan_depth_mono;lia|fixed_literals]|]);fixed_literals. Qed.
Lemma query_literals M q n out:n<=M->bounded_literals M(query q n out).
Proof. intro N;unfold query;constructor;[literal_leaf|apply Forall_app;split;[apply levels_literals,scan_depth_mono,N|fixed_literals]]. Qed.
Lemma atomic_literals M q n out:n<=M->bounded_literals M(atomic q n out).
Proof. intro N;unfold atomic;repeat (apply Forall_app;split;[first [apply query_literals,N|fixed_literals]|]);fixed_literals. Qed.
Lemma simple_literals M q n:q<=M->n<=M->bounded_literals M(simple_requests q n).
Proof. intros Q N;unfold simple_requests;repeat (apply Forall_app;split;[first [apply atomic_literals,N|fixed_literals]|]);fixed_literals. Qed.
Lemma apply_literals M q n:q<=M->n<=M->bounded_literals M(apply_jobs q n).
Proof. intros Q N;unfold apply_jobs;repeat (apply Forall_app;split;[first [apply query_literals,N|fixed_literals]|]);fixed_literals. Qed.
Lemma ends_literals M q n:q<=M->n<=M->bounded_literals M(endpoints q n).
Proof. intros Q N;unfold endpoints;repeat (apply Forall_app;split;[first [apply query_literals,N|fixed_literals]|]);fixed_literals. Qed.
Lemma fringes_literals M q n:q<=M->n<=M->bounded_literals M(fringes q n).
Proof. intros Q N;unfold fringes;repeat (apply Forall_app;split;[first [apply query_literals,N|fixed_literals]|]);apply query_literals,N. Qed.
Lemma steps_literals M q cap n mode:q<=M->cap<=M->n<=M->bounded_literals M(checked_steps q cap n mode).
Proof. intros Q C N;destruct mode;unfold checked_steps;apply Forall_app;split.
 all:first [unfold prepared;repeat (apply Forall_app;split;[first [apply fringes_literals;assumption|fixed_literals]|]);fixed_literals|apply Forall_app;split;fixed_literals]. Qed.
Lemma head_literals M n e h: n<=M->stride e<=M->row_count e h<=M->h<=M->bounded_literals M(heads n e h).
Proof. intros N E Q H;unfold heads,layout;apply Forall_app;split;[apply Forall_app;split|].
 - fixed_literals.
 - unfold coords;constructor;[|fixed_literals].
   change(immediate_max(PRAMMatrix.shift e index)<=immediate_limit M);rewrite(proj2(proj2(shift_neutral e index)));cbn;lia.
 - fixed_literals. Qed.
Lemma table_literals M n h cap a:n<=M->row_count(scan_depth n)h<=M->h<=M->cap<=M->a<=M->
 bounded_literals M(table_program n h cap a).
Proof. intros N Q H C A;assert(T:stride(scan_depth n)<=M)by(unfold row_count in Q;nia).
 unfold table_program;apply Forall_app;split;[apply head_literals;assumption|apply Forall_app;split;[apply rectangle_literals;assumption|fixed_literals]]. Qed.
Lemma ordinary_literals M q cap:q<=M->cap<=M->bounded_literals M(ordinary q cap).
Proof. intros Q C;fixed_literals. Qed.
Lemma fresh_literals M q:q<=M->bounded_literals M(fresh_jobs q).
Proof. intro Q;fixed_literals. Qed.
Theorem controller_literals mode n q a cap fresh steps:let M:=width_limit mode n q a cap fresh steps in
 bounded_literals M(schedule mode n q a cap fresh steps).
Proof. intros M;assert(Inputs:n+q+a+cap+fresh+steps<=M)by(unfold M,width_limit;lia);unfold schedule;apply Forall_app;split.
 - destruct mode;[constructor|apply table_literals;try lia;unfold M,width_limit,row_count;pose proof(stride_pos(scan_depth n));nia].
 - apply Forall_app;split;[exact(fresh_literals M q ltac:(lia))|].
   apply Forall_app;split;[exact(rectangle_literals M q fresh a ltac:(lia)ltac:(lia)ltac:(lia))|].
   apply Forall_app;split;[exact(apply_literals M q a ltac:(lia)ltac:(lia))|].
   apply Forall_app;split;[exact(simple_literals M q a ltac:(lia)ltac:(lia))|].
   apply Forall_app;split;[exact(ordinary_literals M q cap ltac:(lia)ltac:(lia))|].
   apply Forall_app;split;[exact(ends_literals M q a ltac:(lia)ltac:(lia))|].
   apply Forall_app;split;[fixed_literals|apply steps_literals;lia]. Qed.
