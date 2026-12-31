From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RecordRequests RecordDecision ParallelJudgments PRAMScan PRAMProgram PRAMTables
 PRAMJobs PRAMState PRAMBatch PRAMPathPair PRAMLiteral PRAMResult PRAMDispatch.
Import ListNotations.

Definition first_phase j:=match j with series tr=>[tr] | joined jobs=>jobs end.
Definition second_phase j:=match j with series _=>[]|joined jobs=>history (merge_program jobs) (merge_state jobs) end.
Lemma phase_cost j:fleet_work (first_phase j)+work (second_phase j)=meter j /\
  fleet_span (first_phase j)<=depth j /\span (second_phase j)<=depth j.
Proof. destruct j as [tr|jobs].
  - change (work tr+0+0=work tr /\Nat.max (span tr) 0<=span tr /\0<=span tr);lia.
  - split;[reflexivity|];unfold first_phase,second_phase,depth,all_span;lia.
Qed.
Lemma phase_legal j:legal j ->Forall (Forall legal_stage) (first_phase j) /\Forall legal_stage (second_phase j).
Proof. destruct j;cbn [legal second_phase first_phase];intuition (auto with datatypes). Qed.
Definition all_first jobs:=flat_map first_phase jobs.
Definition all_second jobs:=map second_phase jobs.
Definition task_work jobs:=fold_right (fun j n=>meter j+n) 0 jobs.
Lemma parallel_phases jobs cap:
  Forall legal jobs->Forall (fun j=>depth j<=cap) jobs ->
  let a:=all_first jobs in let b:=all_second jobs in
  Forall (Forall legal_stage) a /\Forall (Forall legal_stage) b /\fleet_work a+fleet_work b=task_work jobs /\
  fleet_span a+fleet_span b<=2*cap.
Proof.
  intros A;induction A;intros D a b;[cbn;intuition (constructor||lia)|]. inversion D as [|? ? Z DZ];subst.
  destruct (IHA DZ) as (L&R&W&T);destruct (phase_cost x) as [X [U V]];destruct (phase_legal x H) as [Y K].
  assert (G:forall jlist,Forall (fun j=>depth j<=cap) jlist ->fleet_span (all_first jlist)<=cap /\fleet_span (all_second jlist)<=cap).
  { intros jl;induction 1;[simpl;lia|];
    unfold all_first,all_second in *;cbn [flat_map map];rewrite fleet_span_app,fleet_span_cons;pose proof (phase_cost x0);lia. }
  destruct (G _ D) as [T1 T2];split;[unfold a,all_first;cbn [flat_map];now apply Forall_app|];split;[constructor;auto|].
  split;[unfold a,b,all_first,all_second;cbn [flat_map map];rewrite fleet_work_app,fleet_work_cons;
    change (task_work (x::l)) with (meter x+task_work l);unfold all_first,all_second in W;lia|fold a in T1;fold b in T2;lia].
Qed.
Definition task_words jobs i:=completed_task (nth i jobs (simple true)).
Definition normalize n:=Command n 0 0 0 (Publish Lane (eqE (ReadAt LeftBank Lane) (Const 1))).
Definition final_program (jobs:list task):=[normalize (length jobs)]++conjunction (length jobs) 0 1 2.
Definition initial jobs :store:=fun _=>task_words jobs.
Definition final_value jobs:=run (final_program jobs) (initial jobs) 2 0.
Lemma final_read jobs:let tr:=history (final_program jobs) (initial jobs) in let n:=length jobs in
  Forall legal_stage tr /\work tr<=40*(n+1)*(scan_depth n+1) /\span tr<=40*(scan_depth n+1) /\
  (final_value jobs=1 <->Forall (fun j=>completed_task j=1) jobs).
Proof.
  intros tr n;set (c:=normalize n);set (m:=transition c (initial jobs));
   destruct (command_lane c (initial jobs) ltac:(intros;reflexivity)) as [L E].
  destruct (uniform_blocks c (initial jobs) 7 ltac:(simpl;lia)) as [U V];change (width c) with n in U.
  destruct (conjunction_run n 0 1 2 m) as (Q&W&D&B&_).
  change tr with (as_stage c (initial jobs)::history (conjunction n 0 1 2) m);split;[now constructor|].
  rewrite work_cons,span_cons;split;[nia|];split;[lia|];unfold final_value,final_program;cbn [List.app run];fold n c m;rewrite B.
  rewrite Forall_forall;assert (P:forall i,i<n ->(m 0 i<>0 <->task_words jobs i=1)).
  {intros i I;specialize (E _ I);change (m 0 i=Nat.b2n (task_words jobs i=?1)) in E;rewrite E;destruct (Nat.eqb_spec (task_words jobs i) 1);intuition discriminate. }
  split;intros H.
  - intros z Z;apply In_nth_error in Z as [k K];assert (I:k<n) by (apply nth_error_Some;congruence).
    specialize (H k I);apply P in H;auto;unfold task_words in H;now rewrite (nth_error_nth _ _ _ K) in H.
  - intros i I;apply P;auto;apply H,nth_In;auto.
Qed.
Definition slot xs D i:=nth_error (at_node xs D (i/4)) (i mod 4).
Definition bit_at xs D a ranks i:=match slot xs D i with Some d=>test xs D a ranks d|None=>true end.
Definition step_at xs D d a ranks h i:=match slot xs D i with Some r=>dispatch xs D d a ranks h (i/4) r|None=>simple true end.
Definition slots (xs:list record):=seq 0 (4*length xs).
Definition terms xs D d a ranks h:=map (step_at xs D d a ranks h) (slots xs).
Definition weight xs D a i:=match slot xs D i with Some r=>charge xs D a r|None=>1 end.
Definition mass xs D a:=fold_right (fun i n=>weight xs D a i+n) 0 (slots xs).
Lemma slot_decision xs D a ranks :
  Forall (fun i=>bit_at xs D a ranks i=true) (slots xs) <->forallb (at_record xs D a ranks) (seq 0 (length xs))=true.
Proof.
  rewrite Forall_forall,forallb_forall;split;intros H.
  - intros p P;apply in_seq in P;unfold at_record;rewrite forallb_forall;intros r R.
    apply In_nth_error in R as [k K];pose proof (bounded_fanout xs D p) as F;
      assert (B:k<length (at_node xs D p)) by (apply nth_error_Some;congruence).
    specialize (H (k+p*4) ltac:(apply in_seq;unfold slots;lia));unfold bit_at,slot in H;
      rewrite Nat.div_add,Nat.Div0.mod_add,Nat.div_small,Nat.mod_small in H by lia;cbn [Nat.add] in H;now rewrite K in H.
  - intros i I;apply in_seq in I;unfold bit_at,slot;destruct (nth_error _ _) as [r|] eqn:K;auto.
    specialize (H (i/4) ltac:(apply in_seq;split;[lia|apply Nat.Div0.div_lt_upper_bound;lia]));
      unfold at_record in H;rewrite forallb_forall in H;apply H;exact (nth_error_In _ _ K).
Qed.

Lemma sum_member {A} (f:A->nat) xs i : In i xs->f i<=fold_right (fun x n=>f x+n) 0 xs.
Proof. induction xs;[contradiction|];intros [<-|I];cbn [fold_right];[lia|specialize (IHxs I);lia]. Qed.
Lemma task_sum {A} (xs:list A) (at_:A->task) (cost:A->nat) rate :
  (forall x,In x xs ->meter (at_ x)<=cost x*rate) ->
  task_work (map at_ xs)<=fold_right (fun x n=>cost x+n) 0 xs*rate.
Proof. induction xs;[simpl;lia|];intro C;specialize (IHxs ltac:(intros;apply C;right;assumption));
  specialize (C a (or_introl eq_refl));change (meter (at_ a)+task_work (map at_ xs)<=(cost a+fold_right (fun x n=>cost x+n) 0 xs)*rate);nia. Qed.
Definition indexed_inputs xs D d a:=forall i r,In i (slots xs)->slot xs D i=Some r ->request_inputs xs D d a (i/4) r.
Theorem record_fleet xs D d a ranks h n : width_ok d ->PRAMOperands.storage (rows d) (ptr d) (count d) a->
  layout (rows d) (ends d) (catalog_rows d) ->length (text d)<=n->mass xs D a<=n ->4*length xs<=n -> indexed_inputs xs D d a ->
  let jobs:=terms xs D d a ranks h in let p:=all_first jobs in let q:=all_second jobs in
  let r:=history (final_program jobs) (initial jobs) in
  Forall (Forall legal_stage) p /\Forall (Forall legal_stage) q /\Forall legal_stage r /\
  fleet_work p+fleet_work q+work r<=1540*(n+1)*(scan_depth (n+1)+1) /\
  fleet_span p+fleet_span q+span r<=3040*(scan_depth (n+1)+1) /\
  (final_value jobs=1 <->forallb (at_record xs D a ranks) (seq 0 (length xs))=true).
Proof.
  intros W S G N M K I jobs p q rr;set (rate:=1500*(scan_depth (n+1)+1)).
  assert (Ar:forall i,In i (slots xs) -> meets (step_at xs D d a ranks h i) (bit_at xs D a ranks i) (weight xs D a i) n).
  { intros i J;pose proof (sum_member (weight xs D a) _ _ J) as C;fold (mass xs D a) in C.
    unfold step_at,bit_at,weight in *;destruct (slot xs D i) as [r|] eqn:E;[|apply scalar_meets;lia].
    apply record_request_pram;auto;lia. }
  assert (Wj:task_work jobs<=mass xs D a*rate).
  { apply task_sum;intros i J;destruct (Ar i J) as [_ [Work _]];unfold rate;nia. }
  assert (Bound:Forall (fun j=>depth j<=rate) jobs /\Forall legal jobs).
  {split;apply Forall_forall;intros t T;apply in_map_iff in T as [i [<- J]];destruct (Ar i J) as [[L _] [U V]];assumption. }
  destruct Bound as [H Z];destruct (parallel_phases jobs rate Z H) as (L&O&B&T);fold p q in L,O,B,T.
  destruct (final_read jobs) as (R&U&V&Read);fold rr in R,U,V.
  assert (NJ:length jobs=4*length xs) by (unfold jobs,terms,slots;rewrite length_map,length_seq;reflexivity).
  pose proof (scan_depth_mono (length jobs) (n+1) ltac:(lia)) as DK.
  split;[exact L|];split;[exact O|];split;[exact R|];split.
  - rewrite B;unfold rate in Wj;pose proof (Nat.mul_le_mono_r _ _ rate M);fold rate in Wj;unfold rate in *;nia.
  - split;[unfold rate in T;lia|];rewrite Read,<-slot_decision;unfold jobs,terms;rewrite Forall_map,!Forall_forall.
    split;intros Hh i J;specialize (Hh i J);destruct (Ar _ J) as [[_ Equ] _];tauto.
Qed.
