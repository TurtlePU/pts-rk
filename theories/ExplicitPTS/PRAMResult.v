From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import ClosedTarget Intervals Streaming CompactViews RecordRequests PRAMScan PRAMNames PRAMProgram
  PRAMTables PRAMInline PRAMInlineProgram PRAMBorrow PRAMClassifyProgram PRAMState PRAMJobs PRAMPaths PRAMPathPair PRAMLiteral PRAMHeads.
Import ListNotations.

Inductive task:=series (tr:list stage)|joined (workers:list (list stage)).
Definition meter j:=match j with series tr=>work tr | joined jobs=>all_cost jobs end.
Definition depth j:=match j with series tr=>span tr | joined jobs=>all_span jobs end.
Definition completed_task j:=match j with series tr=>job_port tr | joined jobs=>merge_jobs jobs end.
Definition legal j:=match j with series tr=>Forall legal_stage tr | joined jobs=>Forall (Forall legal_stage) jobs /\
  Forall legal_stage (history (merge_program jobs) (merge_state jobs)) end.
Definition realizes j bit:=legal j /\ (completed_task j=1 <-> bit=true).

Lemma inline_last arg cells target :
  let tr:=full_inline arg cells target in let s:=last tr (scalar 0) in
  lanes s=1 /\ output s 0=Nat.b2n (generated_eq arg cells target).
Proof.
  intros tr s;unfold s,tr,full_inline;set (t:=length target);set (b:=length cells).
  destruct (Nat.leb_spec b t) as [B|B].
  - destruct (Nat.eqb_spec (starts (length arg) cells b) t) as [L|M].
    + unfold inline_output;fold t b;rewrite !app_assoc,last_append_one;split;[reflexivity|now apply reduced_verdict].
    + rewrite app_nil_r;unfold preparation;fold t b;rewrite !app_assoc,last_append_one;split;[reflexivity|].
      cbn [extent_stage output]; unfold generated_eq;fold t b;
      change (Nat.b2n (starts (length arg) cells b=?t)=Nat.b2n (((b<=?t)&&(starts (length arg) cells b=?t))&&forallb (fun i=>token_word (generated arg cells i)=?PRAMRows.tokens_at target i) (seq 0 t)));
      rewrite (proj2 (Nat.eqb_neq _ _) M),andb_false_r;reflexivity.
  - split;[reflexivity|];unfold generated_eq;fold t b;change (0=Nat.b2n (((b<=?t)&&(starts (length arg) cells b=?t))&&forallb (fun i=>token_word (generated arg cells i)=?PRAMRows.tokens_at target i) (seq 0 t)));rewrite (proj2 (Nat.leb_gt _ _) B);reflexivity.
Qed.
Lemma scalar_task x : let j:=series [scalar (Nat.b2n x)] in
  realizes j x /\ meter j<=3 /\ depth j<=3.
Proof.
  intro j;split.
  - split;[constructor;[apply scalar_legal|constructor]|].
    unfold completed_task,j,job_port;cbn [last];rewrite barrier_exact by (apply scalar_legal||exact Nat.lt_0_1);
      cbn [scalar output];destruct x;intuition discriminate.
  - unfold j;cbn [meter depth];rewrite work_cons,span_cons;change (work []) with 0;change (span []) with 0;
    pose proof (static_bound (scalar (Nat.b2n x)) 1 3 ltac:(reflexivity) ltac:(reflexivity));lia.
Qed.
Lemma inline_task v T : let j:=series (view_stages v T) in let t:=size T in
  realizes j (demand_value v T) /\meter j<=360*(t+1)*(scan_depth t+1) /\depth j<=360*(scan_depth t+1).
Proof.
  intros j t;destruct (inline_demand_pram v T) as (L&W&D&_);split;[|split;assumption].
  split;[exact L|];unfold j,completed_task,job_port;destruct v as [q|];[|change (completed (scalar 0) 0=1 <-> false=true);rewrite barrier_exact by (apply scalar_legal||exact Nat.lt_0_1);intuition discriminate].
  cbn [view_stages];pose proof (inputs_for_correct q) as In;destruct (inputs_for q) as [a b] eqn:Seq;destruct In as [P E].
  set (tr:=full_inline a b (Intervals.prefix T));destruct (inline_last a b (Intervals.prefix T)) as [S O];fold tr in S,O.
  assert (G:legal_stage (last tr (scalar 0))) by (apply (proj1 (Forall_forall _ _) (proj1 (inline_machine a b (Intervals.prefix T)))),last_member;
    unfold tr,full_inline;destruct (_<=?_);[|discriminate];unfold preparation;discriminate).
  rewrite barrier_exact by (exact G||lia);rewrite O;cbn [demand_value];rewrite compare_view_exact.
  assert (C:forall v,Nat.b2n v=1<->v=true) by (intros [];intuition discriminate).
  rewrite C,generated_eq_spec,E by assumption;split;[apply prefix_inj|intros ->;reflexivity].
Qed.
Definition compare_rank_stage (a b:bank):=let m:=banks a b in let x:=ReadAt LeftBank (Const 0) in
  let p:=Publish Lane (Select x (eqE x (ReadAt RightBank (Const 0))) (Const 0)) in
  Stage 1 m p (fun _=>if a 0=?0 then 0 else Nat.b2n (a 0=?b 0)).
Definition sort_stage (a:bank):=Stage 1 (banks a empty) (Publish Lane (Select (ReadAt LeftBank (Const 0)) (Const 1) (Const 0)))
  (fun _=>if a 0=?0 then 0 else 1).
Lemma link_heads a b : legal_stage (compare_rank_stage a b) /\legal_stage (sort_stage a) /\
  stage_work (compare_rank_stage a b)<=15 /\ stage_span (compare_rank_stage a b)<=15 /\
  stage_work (sort_stage a)<=7 /\ stage_span (sort_stage a)<=7.
Proof.
  split;[split;intros;cbn [compare_rank_stage local inputs write_at execute eval eqE calculate banks fst snd output] in *;auto|].
  split;[split;intros;cbn [sort_stage local inputs write_at execute eval eqE calculate banks fst snd output] in *;auto|].

    pose proof (static_bound (compare_rank_stage a b) 1 15 ltac:(reflexivity) ltac:(simpl;lia));
    pose proof (static_bound (sort_stage a) 1 7 ltac:(reflexivity) ltac:(simpl;lia));lia.
Qed.
Definition sort_task text ptr ranks v:=let a:=head_stage text ptr ranks v in series [a;sort_stage (completed a)].
Theorem sort_task_correct text ptr cnt mem ranks v:base_layout text ptr cnt mem ->
  let j:=sort_task text ptr ranks v in
  realizes j (match demand_rank (contents mem ranks v) with Some _=>true|None=>false end) /\ meter j<=62 /\depth j<=62.
Proof.
  intros L j;destruct (returns_head text ptr cnt mem ranks v L) as [A [W [D E]]];set (s:=head_stage text ptr ranks v) in *.
  destruct (link_heads (completed s) empty) as [_ [B [_ [_ [Q T]]]]];unfold j,sort_task;fold s.
  split;[split;[constructor;[exact A|constructor;[exact B|constructor]]|]|];cbn [completed_task job_port last meter depth].
  - change (completed (sort_stage (completed s)) 0=1 <-> match demand_rank (contents mem ranks v) with Some _=>true|None=>false end=true).
    rewrite barrier_exact by (exact B||exact Nat.lt_0_1);cbn [sort_stage output];rewrite E;destruct (demand_rank _);cbn;intuition discriminate.
  - rewrite !work_cons,!span_cons;change (work []) with 0;change (span []) with 0;lia.
Qed.

Definition rank_task text ptr ranks p f:=let a:=head_stage text ptr ranks (component_rank p) in
  let b:=head_stage text ptr ranks (RecordRequests.literal f) in series [a;b;compare_rank_stage (completed a) (completed b)].
Theorem rank_task_correct text ptr cnt mem ranks p f : base_layout text ptr cnt mem ->
  let j:=rank_task text ptr ranks p f in realizes j (demand_value (contents mem ranks (component_rank p)) (value mem f)) /\
  meter j<=125 /\ depth j<=125.
Proof.
  intros L j;destruct (returns_head text ptr cnt mem ranks (component_rank p) L) as [A [W [D E]]].
  destruct (returns_head text ptr cnt mem ranks (RecordRequests.literal f) L) as [B [V [R U]]].
  set (s:=head_stage text ptr ranks (component_rank p)) in *;set (t:=head_stage text ptr ranks (RecordRequests.literal f)) in *.
  destruct (link_heads (completed s) (completed t)) as [Z [_ [ZW [ZS _]]]];set (z:=compare_rank_stage _ _) in Z,ZW,ZS.
  change j with (series [s;t;z]);split.
  - split;[constructor;[exact A|constructor;[exact B|constructor;[exact Z|constructor]]]|].
    change (completed z 0=1 <-> demand_value (contents mem ranks (component_rank p)) (value mem f)=true).
    rewrite barrier_exact by (exact Z||exact Nat.lt_0_1);unfold z;cbn [compare_rank_stage output];rewrite E,U;
      cbn [contents demand_rank head_rank];unfold ParallelJudgments.rank_view;destruct (ranks p) as [r|];cbn [option_map demand_value demand_rank head_rank encoded];[|intuition discriminate].
    rewrite compare_view_exact;cbn [meaning is_rank];destruct (value mem f) as [i|i|i|o a b];
      cbn [encoded is_rank Nat.eqb];try solve [intuition discriminate];destruct (Nat.eqb_spec r i);cbn;try intuition congruence.
  - cbn [meter depth];rewrite !work_cons,!span_cons;change (work []) with 0;change (span []) with 0;lia.
Qed.
