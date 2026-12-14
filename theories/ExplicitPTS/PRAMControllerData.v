From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import PRAMScan PRAMProgram PRAMState PRAMExpressions PRAMColumns PRAMKernels PRAMMatrix PRAMRetain
 PRAMProbeLevels PRAMRectangle PRAMRangePort PRAMFreshRun PRAMCacheReads PRAMAtomic PRAMAtomicRun PRAMSimplePlan
 PRAMDescriptors PRAMOrdinary PRAMController PRAMStepCells PRAMStepOpen PRAMRagged PRAMPieces PRAMOpenOwners PRAMOpenEmit PRAMOpenResult PRAMCache.
Import ListNotations.

Ltac fixed_keeps:=apply PRAMRetain.retained;repeat (apply Forall_cons;[cbv beta iota delta [PRAMRetain.target atrow port];lia|]);constructor.
Lemma simple_keeps q n s d:(d<235\/237<d<260\/274<d)->forall j,semantics (simple_requests q n) s d j=s d j.
Proof. intros P j;unfold simple_requests;rewrite !semantics_cat;cbn [semantics];rewrite at_other,atomic_kept by lia;
 unfold right_inputs;cbn [semantics];rewrite !at_other,atomic_kept by lia;unfold left_inputs;cbn [semantics];rewrite !at_other,setup_keeps by lia;reflexivity. Qed.
Lemma ordinary_keeps q cap s d:(d<217\/251<d)->d<>276->forall j,semantics (ordinary q cap) s d j=s d j.
Proof. intros P Other;fixed_keeps. Qed.
Lemma apply_keeps q n s d:(d<235\/237<d<260\/262<d<275\/275<d<288\/290<d)->forall j,semantics (apply_jobs q n) s d j=s d j.
Proof. intros P j;unfold apply_jobs;rewrite !semantics_cat;cbn [semantics];rewrite at_other,query_keep by lia;rewrite !at_other by lia;
 unfold candidate_fields;cbn [semantics];now rewrite !at_other by lia. Qed.
Lemma ends_keeps q n s d:(d<235\/237<d<260\/262<d<278\/278<d)->forall j,semantics (endpoints q n) s d j=s d j.
Proof. intros P j;unfold endpoints;rewrite !semantics_cat;cbn [semantics];rewrite at_other,query_keep by lia;now rewrite !at_other by lia. Qed.
Lemma steps_keeps q cap n mode s d:(d<217\/262<d)->d<>277->forall j,semantics (checked_steps q cap n mode) s d j=s d j.
Proof. intros P D j;unfold checked_steps;rewrite app_assoc,semantics_cat;cbn [semantics];rewrite at_other,step_result_keeps by lia;reflexivity. Qed.
Definition table_input (mode:bool) n arena s:=if mode then s else
 semantics (table_program n (S (Nat.sqrt n)) (3*(n+1)*S (Nat.sqrt n)) arena) s.
Definition fresh_input mode n q arena fresh s:=semantics (fresh_jobs q++compare_rows q fresh arena) (table_input mode n arena s).
Definition simple_input mode n q arena fresh s:=semantics (apply_jobs q arena) (fresh_input mode n q arena fresh s).
Definition ordinary_input mode n q arena fresh s:=semantics (simple_requests q arena) (simple_input mode n q arena fresh s).
Definition ends_input mode n q arena cap fresh s:=semantics (ordinary q cap) (ordinary_input mode n q arena fresh s).
Definition flags_input mode n q arena cap fresh s:=semantics (endpoints q arena) (ends_input mode n q arena cap fresh s).
Definition steps_input mode n q arena cap fresh s:=step (atrow q 279 record_flag) (flags_input mode n q arena cap fresh s).
Definition permanent d:=d<211\/300<=d.
Lemma register_flow mode n q arena cap fresh s d:permanent d->
 forall j,
 table_input mode n arena s d j=s d j /\fresh_input mode n q arena fresh s d j=s d j /\
 simple_input mode n q arena fresh s d j=s d j /\ordinary_input mode n q arena fresh s d j=s d j /\
 ends_input mode n q arena cap fresh s d j=s d j /\flags_input mode n q arena cap fresh s d j=s d j /\steps_input mode n q arena cap fresh s d j=s d j.
Proof. unfold permanent;intros P j;
 assert (T:table_input mode n arena s d j=s d j) by (destruct mode;[reflexivity|apply table_keeps;lia]);
 assert (F:fresh_input mode n q arena fresh s d j=s d j) by (unfold fresh_input;rewrite semantics_cat,rect_keeps,fresh_keeps by lia;exact T);
 assert (A:simple_input mode n q arena fresh s d j=s d j) by (unfold simple_input;rewrite apply_keeps by lia;exact F);
 assert (S:ordinary_input mode n q arena fresh s d j=s d j) by (unfold ordinary_input;rewrite simple_keeps by lia;exact A);
 assert (O:ends_input mode n q arena cap fresh s d j=s d j) by (unfold ends_input;rewrite ordinary_keeps by lia;exact S);
 assert (E:flags_input mode n q arena cap fresh s d j=s d j) by (unfold flags_input;rewrite ends_keeps by lia;exact O);
 repeat split;auto;unfold steps_input;rewrite at_other by lia;exact E.
Qed.
Lemma schedule_steps mode n q arena cap fresh stepcap s:
 semantics (schedule mode n q arena cap fresh stepcap) s=
 semantics (checked_steps n stepcap arena mode) (steps_input mode n q arena cap fresh s).
Proof. unfold schedule,steps_input,flags_input,ends_input,ordinary_input,simple_input,fresh_input,table_input;destruct mode;rewrite !semantics_cat;reflexivity. Qed.
Theorem schedule_row mode n q arena cap fresh stepcap s r:r<q->
 let z:=flags_input mode n q arena cap fresh s in
 semantics (schedule mode n q arena cap fresh stepcap) s 279 r=value z r record_flag.
Proof. intros R z;rewrite schedule_steps,steps_keeps by lia;unfold steps_input;apply at_self,R. Qed.
Lemma flag_inputs mode n q arena cap fresh s r:
 let z:=flags_input mode n q arena cap fresh s in let a:=simple_input mode n q arena fresh s in
 let u:=ordinary_input mode n q arena fresh s in let e:=ends_input mode n q arena cap fresh s in
 z 273 r=u 273 r /\z 274 r=u 274 r /\z 275 r=a 275 r /\z 276 r=e 276 r.
Proof. intros z a u e;unfold z,flags_input;rewrite !ends_keeps by lia;fold e;unfold e,ends_input;
 rewrite !ordinary_keeps by lia;fold u;unfold u,ordinary_input;rewrite (simple_keeps q arena _ 275 ltac:(lia));auto. Qed.
