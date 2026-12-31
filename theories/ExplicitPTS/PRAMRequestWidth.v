From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import PRAMProbeLevels NetAdditive NetGain NetFleetWidth PRAMExpressions PRAMColumns PRAMKernels PRAMControllerBounds
 RequestMachine RequestLayout RequestBatch PRAMProgram PRAMState PRAMFinalGate.
Import ListNotations.

Definition phases mode n:=let q:=RequestLayout.lanes mode n in map column
 (batch q 310 (slot_fields mode n)++batch q 316 (view_fields n)++batch q 320 (output_fields n)).
Lemma commands_columns w ops:command_list w (map column ops)=commands w ops.
Proof. induction ops as [|op ops IH];[reflexivity|]. change (PRAMColumns.code w op++command_list w (map column ops)=PRAMColumns.code w op++commands w ops);now rewrite IH. Qed.
Lemma phase_program mode n:command_list 340 (phases mode n)=RequestMachine.program mode n.
Proof. unfold phases;rewrite commands_columns;unfold RequestMachine.program,cols,commands;now rewrite !flat_map_app. Qed.
Lemma safe_phases mode n:Forall (safe_kernel 340) (phases mode n).
Proof. unfold phases;rewrite Forall_map,!Forall_app;split;[|split];
 [apply (allowed_batch _ 310);[lia|change (310+6<=340);lia|apply slot_safe]|
  apply (allowed_batch _ 316);[lia|change (316+3<=340);lia|apply view_safe]|
  apply (allowed_batch _ 320);[lia|change (320+8<=340);lia|apply output_safe]]. Qed.
Lemma duration_batch q start fs:duration (map column (batch q start fs))=RequestBatch.fee fs.
Proof. revert start;induction fs;intros;cbn [batch map duration ticks weight RequestBatch.fee fold_right formula];auto;now rewrite <-IHfs with (start:=S start). Qed.
Lemma duration_phases mode n:duration (phases mode n)=RequestMachine.budget mode.
Proof. unfold phases;rewrite !map_app,!duration_cat,!duration_batch,<-size_uniform with (n:=n);lia. Qed.
Lemma product_phases mode n:product (phases mode n)=product (phases mode 0).
Proof. destruct mode;reflexivity. Qed.
Definition immediate_bound n:=5*n+64.
Inductive literal_shape:=fixed (x:nat)|extent|next|four|five|larger (a b:literal_shape).
Fixpoint read_shape n s:=match s with fixed x=>x|extent=>n|next=>S n|four=>4*n|five=>5*n|larger a b=>Nat.max (read_shape n a) (read_shape n b) end.
Fixpoint fits s:=match s with fixed x=>x<=?64|larger a b=>fits a && fits b|_=>true end.
Lemma limits_shape s n:fits s=true->read_shape n s<=immediate_bound n.
Proof. induction s;cbn [fits read_shape];unfold immediate_bound in *;try lia.
 - now intros H%Nat.leb_le;lia.
 - rewrite andb_true_iff;intros [A B];apply Nat.max_lub;auto.
Qed.
Ltac shape_of n z:=
 lazymatch z with
 |n=>constr:(extent)|S n=>constr:(next)|4*n=>constr:(four)|5*n=>constr:(five)
 |Nat.max ?a ?b=>let x:=shape_of n a in let y:=shape_of n b in constr:(larger x y)
 |_=>let num:=eval vm_compute in z in constr:(fixed num) end.
Ltac bound_cell n:=lazymatch goal with |-literal_ceiling ?k<=_=>
 let z:=eval cbv beta iota zeta delta -[Nat.max Nat.add Nat.mul Nat.sub Nat.pow Nat.div Nat.sqrt Nat.log2 Nat.pred] in (literal_ceiling k) in
 let shape:=shape_of n z in exact (limits_shape shape n eq_refl) end.
Lemma phase_literals mode n:Forall (fun k=>literal_ceiling k<=immediate_bound n) (phases mode n).
Proof. destruct mode;unfold phases;do 17 (apply Forall_cons;[bound_cell n|]);constructor. Qed.
Theorem request_precision mode n h b A B:h<=A->1<=A->immediate_bound n<2^A->A<=B->all_small B b->
 bounded_run h b (RequestMachine.program mode n) (product (phases mode 0)*(B+8*RequestMachine.budget mode*A)).
Proof. intros H One I AB Small;rewrite <-phase_program,<-duration_phases with (n:=n),<-(product_phases mode n);
 apply fleet_width;[exact H|exact One|apply safe_phases| |exact AB|exact Small].
 unfold small_constants;eapply Forall_impl;[|exact (phase_literals mode n)];intros k K;exact (Nat.le_lt_trans _ _ _ K I). Qed.
Theorem gate_precision mode h b A B:h<=A->1<=A->1<2^A->A<=B->all_small B b->
 bounded_run h b (PRAMFinalGate.program mode) (product (gate mode)*(B+8*PRAMFinalGate.cost mode*A)).
Proof. intros H One I AB Small;change (PRAMFinalGate.cost mode) with (duration (gate mode));apply fleet_width;auto.
 - exact (proj1 (allowed_gate mode)).
 - unfold small_constants,gate;constructor;[exact I|constructor].
Qed.
