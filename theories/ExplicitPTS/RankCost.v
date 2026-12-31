From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import PRAMScan PRAMProgram PRAMState MachineRun FrameDriver GroupMachine RadixMachine RangeMachine
  RankSegments RankBlocks RankQueries RankPorts RankPipeline.
Import ListNotations.

Lemma pass_time n p q bits : time (sorting n p q bits)<=bits*(40+16*scan_depth n).
Proof.
  induction bits;[cbn;lia|];cbn [sorting];rewrite (proj2 (append_charge _ _));unfold partition_pass;cbn [time].
  rewrite (proj2 (append_charge _ _));pose proof (scan_charge n q (scan_depth n));
    cbn [time flags scatter lane_program zero_indicator scatter_code bitE beforeE plusE minusE eqE budget expression_bound Nat.max Nat.add];nia.
Qed.
Lemma rank_levels n p k :time (levels n p k)<=400*k.
Proof. induction k;[cbn;lia|];cbn [levels];rewrite (proj2 (append_charge _ _));cbn [time level_command lane_program];
  pose proof (extend_budget n (2^k));lia. Qed.
Lemma rank_queries n p q k :time (queries n p q k)<=500*k.
Proof. induction k;[cbn;lia|];cbn [queries time query_cmd lane_program];pose proof (update_budget (2^k));lia. Qed.
Lemma shift_cost h e :expression_bound (RankPorts.shift h e)=h+expression_bound e.
Proof. induction h;cbn [RankPorts.shift expression_bound];lia. Qed.
Definition rate h:=4000*(h+1)*(scan_depth (2^h)+1).
Lemma pipeline_time h : time (schedule h)<=rate h.
Proof.
  set (n:=2^h);set (q:=10+h).
  pose proof (pass_time n 4 5 (h+h)) as A;pose proof (search_cost (S h)) as B;
  pose proof (rank_levels n 8 h) as C;pose proof (rank_queries n 8 q (S h)) as D.
  assert (Origin:budget (lane_program (by_origin h 3 4 8))<=h+100).
  { cbn [by_origin lane_program budget expression_bound plusE minusE quotient quadruple remainder];rewrite shift_cost;cbn [expression_bound];lia. }
  assert (Other:budget (lane_program (endpoints n 0 1 6))+
    budget (lane_program (init n 2 7 q))+budget (lane_program (answer_cmd n q 7))<=300) by
    (cbv [endpoints init answer_cmd lane_program budget expression_bound item width8 rem8 remainder quotient quadruple plusE minusE ltE eqE maxE Nat.max Nat.add];lia).
  assert (Query:budget (lane_program (bounds (2*n) n (S h) 6 4 7))<=40*S h+20)
    by (cbn [bounds lane_program budget expression_bound];lia).
  unfold schedule,rate;fold n q;repeat rewrite (proj2 (append_charge _ _));cbn [time].
  change (time (construct h 0 4 5)) with (budget (lane_program (tag_bank n 0 4))+time (sorting n 4 5 (h+h))).
  change (budget (lane_program (tag_bank n 0 4))) with 8 || idtac.
  assert (T:budget (lane_program (tag_bank n 0 4))<=10) by (cbn [tag_bank lane_program budget expression_bound plusE];lia).
  nia.
Qed.
Lemma bounded_width n cs : Forall (fun c=>width c<=n) cs ->effort cs<=n*time cs.
Proof. induction 1;cbn [effort time];nia. Qed.
Lemma scan_width n p k cap :n<=cap->Forall (fun c=>width c<=cap) (scan_commands n p k).
Proof. intro N;induction k;cbn [scan_commands];[constructor|];apply Forall_app;split;[exact IHk|constructor;[exact N|constructor]]. Qed.
Lemma sorted_width n p q bits cap : n<=cap -> Forall (fun c=>width c<=cap) (sorting n p q bits).
Proof. intro N;induction bits;cbn [sorting];[constructor|];apply Forall_app;split;[exact IHbits|];unfold partition_pass;
  constructor;[exact N|];apply Forall_app;split;[apply scan_width;auto|constructor;[exact N|constructor]]. Qed.
Lemma level_width n p k:Forall (fun c=>width c<=8*n) (levels n p k).
Proof. induction k;cbn [levels];[constructor|];apply Forall_app;split;[exact IHk|constructor;[cbn [level_command width];lia|constructor]]. Qed.
Lemma query_width n p q k:Forall (fun c=>width c<=8*n) (queries n p q k).
Proof. induction k;cbn [queries];constructor;[cbn [query_cmd width];lia|auto]. Qed.
Lemma pipeline_width h : Forall (fun c=>width c<=8*2^h) (schedule h).
Proof. set (n:=2^h). unfold schedule;fold n;rewrite !Forall_app;repeat split.
    - unfold construct;constructor;[change (n<=8*n);lia|apply sorted_width;fold n;lia].
    - repeat (apply Forall_cons;[cbn [endpoints bounds by_origin init width];fold n;lia|]);constructor.
    - apply level_width.
    - apply query_width.
    - constructor;[change (n<=8*n);lia|constructor].
Qed.
Lemma pipeline_charge h :effort (schedule h)<=8*2^h*rate h /\time (schedule h)<=rate h.
Proof. pose proof (bounded_width _ _ (pipeline_width h));pose proof (pipeline_time h);split;nia. Qed.
Theorem pipeline_cost h m : let n:=2^h in let tr:=history (schedule h) m in work tr<=8*n*rate h /\span tr<=rate h.
Proof.
  intros n tr;pose proof (charged (schedule h) m) as [W T];fold tr in W,T;pose proof (pipeline_time h) as H.
  pose proof (pipeline_charge h) as C;fold n in C;lia.
Qed.
