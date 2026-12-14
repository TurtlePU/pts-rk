From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RAMInput RAMLayout RAMPlacement RAMFileLayout RAMFrameLanes RAMAncestors RAMParents
  Paths TheoremFile ClosedTarget Intervals FileCosts CompactViews CompactMachine CompactScope CompactRecords MarkedCursor BlockNames ParallelJudgments
  RecordRequests RecordDecision FileClass FileBindings FieldChecks RecordContents RawIntervals OperandArena
  PRAMScan PRAMNames PRAMProgram PRAMTables PRAMClassifier PRAMClosed PRAMJobs PRAMBatch PRAMState PRAMPathPair PRAMLiteral
  PRAMOperands PRAMResult PRAMUse PRAMDispatch PRAMFleet PRAMPhysicalBudget PRAMDirectory PRAMTrails.
Import ListNotations.

Lemma arrows_inverse x:shape x->typeof x=Framing.arrows->exists ys,x=arrows_node ys.
Proof. induction x;intros Sh K;unfold typeof in K;destruct t;cbn [shape top Framing.layout fst snd] in K,Sh;try discriminate;
    repeat match goal with H:_ /\ _ |- _=>destruct H end;try discriminate.
  - exists [];reflexivity.
  - match goal with H:[_;_]=[_;_] |- _=>injection H as A B;destruct (raw_inverse x1 ltac:(assumption) ltac:(symmetry;exact A)) as [u ->];
    destruct (IHx2 ltac:(assumption) ltac:(symmetry;exact B)) as [v ->] end;eexists ((_ ,_)::_);reflexivity.
Qed.
Lemma trail_inverse x:shape x->typeof x=Framing.trail->exists l,x=trail_node l.
Proof. destruct x;intros Sh K;unfold typeof in K;destruct t;cbn [shape top Framing.layout fst snd] in K,Sh;try discriminate;
  repeat match goal with H:_ /\ _ |- _=>destruct H end;try discriminate.
  match goal with H:[_;_]=[_;_] |- _=>injection H as A B;destruct (raw_inverse x1 ltac:(assumption) ltac:(symmetry;exact A)) as [u ->];
    destruct (arrows_inverse x2 ltac:(assumption) ltac:(symmetry;exact B)) as [v ->] end;exists (u,v);reflexivity.
Qed.
Lemma actual_trails xs p:physical_tree xs->tag_at xs p=Some eCast ->
 exists l r,RAMPlacement.placed xs (child xs p 2) (trail_node l) /\RAMPlacement.placed xs (child xs p 3) (trail_node r).
Proof.
  intros [root [S [P N]]] Tag;assert (I:p<length xs) by (unfold tag_at in Tag;apply nth_error_Some;intro Q;rewrite Q in Tag;discriminate).
  destruct (all_nodes xs root 0 S P p ltac:(lia)) as [x [X H]];pose proof (known_tag _ _ _ X) as T;rewrite Tag in T.
  destruct x;cbn [top] in T;injection T as <-;cbn [shape Framing.layout snd] in H;
    repeat match goal with L:_ /\ _ |- _=>destruct L end;try discriminate.
  match goal with L:[_;_;_;_]=[_;_;_;_] |- _=>injection L as A B C D;
    destruct (trail_inverse x3 ltac:(assumption) ltac:(symmetry;exact C)) as [l ->];
    destruct (trail_inverse x4 ltac:(assumption) ltac:(symmetry;exact D)) as [r ->] end.
  exists l,r;split;eapply (located_child _ _ _ _ _ X);reflexivity.
Qed.
Definition physical_job xs D d a ranks h i:=match slot xs D i with
  |Some (path_test p q)=>joined (runs xs d p q)
  |Some r=>dispatch xs D d a ranks h (i/4) r|None=>simple true end.
Lemma nonpath_inputs xs f ec es ep el w top er owner request:
  CompactRecords.represents xs f->scoped_file f=true->
  let D:=declared xs f in let d:=PRAMDirectory.arena xs f ec es ep el w top in let a:=data_for xs er in
  storage (rows d) (ptr d) (count d) a->owner<length xs->In request (at_node xs D owner)->
  (forall l r,request<>path_test l r)->request_inputs xs D d a owner request.
Proof.
  intros X V D d a S O R NP;unfold at_node in R;destruct (tag_at xs owner) as [t|] eqn:T;[destruct t|];cbn zeta in R;
    try contradiction;try solve [cbn [In] in R;repeat destruct R as [<-|R];try contradiction;try exact I;exfalso;eapply NP;reflexivity].
  destruct (is_pi xs (statement_pos D name)) eqn:Pi;cbn [In] in R;destruct R as [<-|[]];[|exact Logic.I].
  eapply (use_operands xs f ec es ep el w top er owner name X V S O T Pi).
Qed.
Lemma path_request xs D x p q:In (path_test p q) (at_node xs D x)->
 tag_at xs x=Some eCast /\p=child xs x 2 /\q=child xs x 3.
Proof. unfold at_node;destruct (tag_at xs x) as [t|] eqn:T;[destruct t|];
 try destruct (is_pi _ _);cbn [In];intuition congruence. Qed.

Theorem job_result xs f ec es ep el w top er ranks h i n:
 CompactRecords.represents xs f->scoped_file f=true->
 let D:=declared xs f in let d:=PRAMDirectory.arena xs f ec es ep el w top in let a:=data_for xs er in
 storage (rows d) (ptr d) (count d) a->width_ok d->length (text d)<=n->PRAMFleet.mass xs D a<=n->
 In i (slots xs)->meets (physical_job xs D d a ranks h i) (bit_at xs D a ranks i) (PRAMFleet.weight xs D a i) n.
Proof.
  intros X V D d a S W N M I;pose proof (sum_member (PRAMFleet.weight xs D a) _ _ I) as C;fold (mass xs D a) in C.
  unfold physical_job,bit_at,PRAMFleet.weight in *;destruct (slot xs D i) as [r|] eqn:R;[|apply scalar_meets;lia].
  assert (O:i/4<length xs) by (unfold slots in I;apply in_seq in I;apply Nat.Div0.div_lt_upper_bound;lia).
  apply nth_error_In in R.
  assert (G:PRAMBatch.layout (rows d) (PRAMDispatch.ends d) (catalog_rows d)) by (now apply directory_layout).
  destruct r as [p|p o fo|u v|p q|];try solve [apply record_request_pram;auto;[eapply (nonpath_inputs _ _ _ _ _ _ _ _ _ _ _ X V S O R);discriminate|lia]].
  destruct (path_request _ _ _ _ _ R) as [Tag [-> ->]].
  destruct (actual_trails _ _ (origin_file _ _ X) Tag) as [l [r [P Q]]].
  pose proof (proj2 (proj2 (contents_laws xs))) as Paths.
  assert (Read1:paths a (child xs (i/4) 2)=l) by (now apply Paths).
  assert (Read2:paths a (child xs (i/4) 3)=r) by (now apply Paths).
  cbn [test charge] in *;rewrite Read1,Read2 in *.
  assert (F:framed_region xs) by (apply (every_record Framing.library),framing_exact,X).
  eapply physical_paths;[exact F|intros t x U;apply raw_layout_at;assumption|apply W|exact P|exact Q|lia].
Qed.
Definition jobs xs D d a ranks h:=map (physical_job xs D d a ranks h) (slots xs).
Definition consumed js:=fleet_work (all_first js)+fleet_work (all_second js)+work (history (final_program js) (initial js)).
Definition elapsed js:=fleet_span (all_first js)+fleet_span (all_second js)+span (history (final_program js) (initial js)).
Definition executable js:=Forall (Forall legal_stage) (all_first js) /\Forall (Forall legal_stage) (all_second js) /\
 Forall legal_stage (history (final_program js) (initial js)).
Theorem file_fleet xs f ec es ep el w top er ranks h n:
 CompactRecords.represents xs f->scoped_file f=true->
 let D:=declared xs f in let d:=PRAMDirectory.arena xs f ec es ep el w top in let a:=data_for xs er in
 storage (rows d) (ptr d) (count d) a->width_ok d->length (text d)<=n->8*length xs<=n->
 let js:=jobs xs D d a ranks h in executable js /\consumed js<=1540*(n+1)*(scan_depth (n+1)+1) /\
 elapsed js<=3040*(scan_depth (n+1)+1) /\
 (final_value js=1 <->forallb (at_record xs D a ranks) (seq 0 (length xs))=true).
Proof.
  intros X V D d a S W Len Sz js.
  assert (Mass:mass xs D a<=n) by (eapply Nat.le_trans;[apply (physical_file_budget _ _ _ _ X);[intros p t P;now apply read_raw_valid|apply (proj2 (proj2 (contents_laws xs)))]|exact Sz]).
  pose proof (job_result xs f ec es ep el w top er ranks h) as JR;fold a d D in JR.
  assert (A:forall i,In i (slots xs)->meets (physical_job xs D d a ranks h i) (bit_at xs D a ranks i) (PRAMFleet.weight xs D a i) n)
    by (intros i I;apply JR;assumption).
  set (rate:=1500*(scan_depth (n+1)+1)).
  assert (Total:task_work js<=mass xs D a*rate) by (apply task_sum;intros i I;destruct (A _ I) as [_ [Work _]];unfold rate;nia).
  assert (B:Forall (fun j=>depth j<=rate) js /\Forall legal js) by (split;apply Forall_forall;intros t T;apply in_map_iff in T as [i [<- J]];destruct (A _ J) as [[L _] [U E]];assumption).
  destruct B as [B L];destruct (parallel_phases js rate L B) as [L1 [L2 [C E]]];destruct (final_read js) as [L3 [Cost [Depth Read]]].
  assert (Nj:length js=4*length xs) by (unfold js,jobs,slots;rewrite length_map,length_seq;reflexivity).
  pose proof (scan_depth_mono (length js) (n+1) ltac:(lia)) as K.
  split;[unfold executable;auto|];split.
  - unfold consumed;rewrite C;pose proof (Nat.mul_le_mono_r _ _ rate Mass);unfold rate in *;nia.
  - split;[unfold elapsed,rate in *;lia|]. rewrite Read,<-slot_decision;unfold js,jobs;rewrite Forall_map,!Forall_forall.
    split;intros Hh i J;specialize (Hh i J);destruct (A _ J) as [[_ Equ] _];tauto.
Qed.
