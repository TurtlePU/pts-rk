From Stdlib Require Import Arith.PeanoNat Lia Lists.List setoid_ring.ArithRing.
From PTSrk.ExplicitPTS Require Import NetBits Serial NetFrontRates.
From PTSrk.ExplicitPTS.research Require Import RadixPartition RadixInteraction.
From PTSrk.ExplicitPTS Require RAMPortGraph RAMPortTrace.
From PTSrk.ExplicitPTS.research Require RadixPorts.
Import ListNotations.


(** [pass] pays for a fork, joining its two zero and its two one outputs,
    a record leaf consuming a key bit, and the final join.  The physical
    pass theorem below uses this same allowance. *)
Definition pass_work (k : nat) := 32*k.
Definition pass_rounds (h : nat) := 16*(h+1).
Definition sort_work (k width : nat) := width * pass_work k.
Definition sort_rounds (h width : nat) := width * pass_rounds (h+width).

(** Roll out the real [Loop]/[Finish] machine. The lower bound charges
    one key-bit visit per input leaf on every pass; it holds for repeated
    equal keys too. The final [Loop 0] step produces the answer. *)
Theorem sort_execution {A} width (t:bank A) :
  exists d w,
    path (Loop width t) d w (Answer (Nat.iter width (pass_map (@pop_bit A)) t)) /\
    d <= 1+width*(3*(opt_height t+width)+4) /\
    width*opt_leaves t+1 <= w <= 1+width*(5*opt_leaves t+3).
Proof.
  revert t; induction width as [|width IH]; intro t.
  - exists 1,1. split; [|cbn;lia].
    change (path (Loop 0 t) 1 (1+0) (Answer t)); eapply next; [reflexivity|constructor].
  - set (u:=pass_map (@pop_bit A) t).
    destruct (pass_exec width t) as [d [v [Go [D V]]]]. fold u in Go.
    destruct (IH u) as [e [z [End [E Z]]]].
    pose proof (pass_map_leaves (@pop_bit A) t) as Count.
    pose proof (pass_map_height (@pop_bit A) t) as Height.
    change (@opt_leaves (cursor A) u = @opt_leaves (cursor A) t) in Count.
    change (@opt_height (cursor A) u <= S (@opt_height (cursor A) t)) in Height.
    rewrite Count in Z.
    exists (d+e),(v+z); split.
    + replace (Nat.iter (S width) (pass_map (@pop_bit A)) t)
        with (Nat.iter width (pass_map (@pop_bit A)) u).
      * exact (path_link Go End).
      * unfold u; symmetry; apply Nat.iter_succ_r.
    + split; [|cbn [Nat.mul];nia].
      assert (D1: 3*opt_height t+4 <= 3*(opt_height t+S width)+4) by lia.
      assert (D2: width*(3*(@opt_height (cursor A) u+width)+4) <=
                  width*(3*(opt_height t+S width)+4)).
      { apply Nat.mul_le_mono_l;lia. }
      rewrite Nat.mul_succ_l. lia.
Qed.

Theorem sort_budget_sound {A} (t:bank A) slots width :
  0<slots -> opt_leaves t<=slots -> 0<width ->
  exists d w, path (Loop width t) d w (Answer (Nat.iter width (pass_map (@pop_bit A)) t)) /\
    d<=sort_rounds (opt_height t) width /\ w<=sort_work slots width.
Proof.
  intros Spos Cap Wpos. destruct (sort_execution width t) as [d [w [Go [D V]]]].
  exists d,w;split;[exact Go|]. split.
  - unfold sort_rounds,pass_rounds. nia.
  - unfold sort_work,pass_work. nia.
Qed.

(** [per_level] is a fixed number of narrow sorts per doubling level.
    The [wide_passes] whole-index sorts are performed only once. *)
Definition stacked_work levels narrow wide key_width per_level wide_passes :=
  per_level * levels * sort_work narrow key_width +
  wide_passes * sort_work wide key_width.

Definition work_factor narrow_factor wide_factor key_factor per_level wide_passes :=
  32 * key_factor * (per_level*narrow_factor + wide_passes*wide_factor).

Theorem stacked_sort_work q levels narrow wide width nfac wfac kfac per_level wide_passes :
  narrow <= nfac*(q+1) ->
  wide <= wfac*(q+1)*levels ->
  width <= kfac*levels ->
  stacked_work levels narrow wide width per_level wide_passes <=
    work_factor nfac wfac kfac per_level wide_passes * (q+1) * levels^2.
Proof.
  intros N W K. unfold stacked_work, sort_work, pass_work, work_factor.
  eapply Nat.le_trans with (m := per_level*levels*
      ((kfac*levels)*(32*(nfac*(q+1)))) +
    wide_passes*((kfac*levels)*(32*(wfac*(q+1)*levels)))).
  - repeat apply Nat.add_le_mono || apply Nat.mul_le_mono; auto.
  - apply Nat.eq_le_incl. cbn [Nat.pow]; ring.
Qed.

Lemma serial_padding multiplier q : 0 < multiplier ->
  (q+1)*NetBits.exponent q <= 2*(Serial.bits multiplier q+1).
Proof.
  intros M. destruct q as [|q]; [cbv;lia|].
  set (levels := NetBits.exponent (S q)).
  change ((S q+1)*levels <= 2*((S q)*(multiplier*levels)+1)).
  assert (W : levels <= multiplier*levels) by nia.
  assert (B : S q*levels <= S q*(multiplier*levels)) by
    (apply Nat.mul_le_mono_l; exact W).
  assert (L : levels <= S q*levels) by (cbn;lia).
  lia.
Qed.

Lemma word_count_le_bits multiplier q : 0<multiplier -> q <= Serial.bits multiplier q.
Proof.
  intro M. pose proof (NetBits.exponent_pos q) as L.
  change (q<=q*(multiplier*NetBits.exponent q)).
  rewrite <- (Nat.mul_1_r q) at 1.
  apply Nat.mul_le_mono_l; nia.
Qed.

Theorem serial_sort_work q multiplier nfac wfac kfac per_level wide_passes
    narrow wide width : let levels := NetBits.exponent q in
  0 < multiplier ->
  narrow <= nfac*(q+1) ->
  wide <= wfac*(q+1)*levels ->
  width <= kfac*levels ->
  stacked_work levels narrow wide width per_level wide_passes <=
    2*work_factor nfac wfac kfac per_level wide_passes *
    (Serial.bits multiplier q+1) * Nat.log2_up (Serial.bits multiplier q+2).
Proof.
  intros levels M N W K.
  eapply Nat.le_trans; [eapply stacked_sort_work; eassumption|].
  set (factor := work_factor nfac wfac kfac per_level wide_passes).
  assert (L : 0<levels) by apply NetBits.exponent_pos.
  pose proof (word_count_le_bits multiplier q M) as Q.
  assert (Mon : levels <= Nat.log2_up (Serial.bits multiplier q+2)) by
    (unfold levels, NetBits.exponent; apply Nat.log2_up_le_mono;lia).
  pose proof (serial_padding multiplier q M) as Pad. fold levels in Pad.
  replace (factor*(q+1)*levels^2) with (factor*((q+1)*levels)*levels)
    by (cbn [Nat.pow];ring).
  apply Nat.mul_le_mono; [|exact Mon].
  replace (2*factor*(Serial.bits multiplier q+1))
    with (factor*(2*(Serial.bits multiplier q+1))) by ring.
  now apply Nat.mul_le_mono_l.
Qed.

(** At most [batch_factor * levels] consecutive sorts have at most
    [key_factor * levels] passes apiece.  Each pass increases rope
    height by at most one.  The starting height includes the forks
    needed to gather archived roots. *)
Definition sequence_rounds initial_height batches width :=
  batches * sort_rounds (initial_height+batches*width) width.

Theorem sequence_rounds_bound levels hfac bfac kfac initial_height batches width :
  0<levels ->
  initial_height<=hfac*levels^2 ->
  batches<=bfac*levels ->
  width<=kfac*levels ->
  sequence_rounds initial_height batches width <=
    16*bfac*kfac*(hfac+bfac*kfac+kfac+1)*levels^4.
Proof.
  intros L H B K. unfold sequence_rounds, sort_rounds, pass_rounds.
  assert (Level : levels<=levels^2) by (cbn [Nat.pow];nia).
  assert (P : batches*width <= (bfac*kfac)*levels^2).
  { replace ((bfac*kfac)*levels^2) with ((bfac*levels)*(kfac*levels))
      by (cbn [Nat.pow];ring).
    now apply Nat.mul_le_mono. }
  assert (Height : initial_height + batches*width + width + 1 <=
    (hfac+bfac*kfac+kfac+1)*levels^2).
  { assert (small: kfac*levels <= kfac*levels^2) by (now apply Nat.mul_le_mono_l).
    rewrite !Nat.mul_add_distr_r. lia. }
  eapply Nat.le_trans with (m := (bfac*levels)*
    ((kfac*levels)*(16*((hfac+bfac*kfac+kfac+1)*levels^2)))).
  - repeat apply Nat.mul_le_mono; auto.
  - apply Nat.eq_le_incl. cbn [Nat.pow]; ring.
Qed.

Theorem serial_rounds (initial_factor batch_factor key_factor : nat) :
  exists C, forall multiplier q h batches width, let levels := NetBits.exponent q in
  0<multiplier ->
  h<=initial_factor*levels^2 ->
  batches<=batch_factor*levels ->
  width<=key_factor*levels ->
  sequence_rounds h batches width <= C*(Serial.bits multiplier q+1).
Proof.
  destruct (NetFrontRates.absorb_power 4) as [D PD].
  set (F:=16*batch_factor*key_factor*
    (initial_factor+batch_factor*key_factor+key_factor+1)).
  exists (4*D*F). intros multiplier q h batches width levels M H B K.
  pose proof (NetBits.exponent_pos q) as L. fold levels in L.
  eapply Nat.le_trans; [eapply sequence_rounds_bound; eassumption|]. fold F.
  pose proof (NetBits.ex_bound q) as [Low High]. fold levels in Low,High.
  specialize (PD (Nat.pred levels)).
  replace (Nat.pred levels+1) with levels in PD by lia.
  pose proof (word_count_le_bits multiplier q M) as Q.
  eapply Nat.le_trans with (m:=F*(D*(2^(Nat.pred levels)))).
  - apply Nat.mul_le_mono_l; exact PD.
  - nia.
Qed.

(** A supplied list of sort invocations has one physical maximal-round path
    per input graph. Rounds and contractions add when invocations run in
    sequence. The programs that supply these banks have separate costs. *)
Section PhysicalBatches.
Context {A:Set} (wire:A).
Inductive batch_paths (width:nat) :
    list (bank RadixPorts.bytes) -> nat -> nat -> Prop :=
| batch_nil : batch_paths width [] 0 0
| batch_cons t ts dt wt ds ws :
    RAMPortTrace.path RadixPorts.positive RadixPorts.table
      (RadixPorts.diagram (Loop width t) (RAMPortGraph.var wire)) dt wt
      (RadixPorts.diagram (Answer (Nat.iter width (pass_map (@pop_bit RadixPorts.bytes)) t))
        (RAMPortGraph.var wire)) ->
    batch_paths width ts ds ws ->
    batch_paths width (t::ts) (dt+ds) (wt+ws).

Lemma execute_batch slots width ts : 0<slots -> 0<width ->
  Forall (fun t => opt_leaves t<=slots) ts ->
  exists d w, batch_paths width ts d w /\ w<=length ts * sort_work slots width.
Proof.
  intros P W B; induction B as [|t ts Bound Tail IH].
  - exists 0,0;split;[constructor|lia].
  - destruct (sort_budget_sound t slots width P Bound W) as [d [v [Go [_ V]]]].
    destruct IH as [e [z [End Z]]]. exists (d+e),(v+z);split.
    + constructor; [now apply RadixPorts.transport|exact End].
    + cbn [length Nat.mul];lia.
Qed.

Theorem physical_batch_serial_work q multiplier nfac wfac kfac per_level wide_passes
    narrow wide width local global : let levels := NetBits.exponent q in
  0<multiplier -> 0<narrow -> 0<wide -> 0<width ->
  narrow<=nfac*(q+1) -> wide<=wfac*(q+1)*levels -> width<=kfac*levels ->
  length local<=per_level*levels -> length global<=wide_passes ->
  Forall (fun t => opt_leaves t<=narrow) local ->
  Forall (fun t => opt_leaves t<=wide) global ->
  exists d w e v, batch_paths width local d w /\ batch_paths width global e v /\
    w+v<=2*work_factor nfac wfac kfac per_level wide_passes *
      (Serial.bits multiplier q+1)*Nat.log2_up (Serial.bits multiplier q+2).
Proof.
  intros levels M P Q K N W Keys L G Local Global.
  destruct (execute_batch narrow width local P K Local) as [d [w [Run B]]],
           (execute_batch wide width global Q K Global) as [e [v [Done D]]].
  exists d,w,e,v;split;[exact Run|];split;[exact Done|].
  eapply Nat.le_trans; [|exact (serial_sort_work q multiplier nfac wfac kfac per_level
    wide_passes narrow wide width M N W Keys)].
  unfold stacked_work;apply Nat.add_le_mono.
  - eapply Nat.le_trans;[exact B|];apply Nat.mul_le_mono_r,L.
  - eapply Nat.le_trans;[exact D|];apply Nat.mul_le_mono_r,G.
Qed.
Lemma padded_batch_lower width rows ts :
  Forall (fun t => rows<=opt_leaves t) ts ->
  exists d w, batch_paths width ts d w /\ length ts*(width*rows)<=w.
Proof.
  induction 1 as [|t ts Bound Tail IH].
  - exists 0,0;split;[apply batch_nil|reflexivity].
  - destruct (sort_execution width t) as [d [v [Go [_ V]]]],
             IH as [e [z [End Z]]]. exists (d+e),(v+z);split.
    + constructor; [now apply RadixPorts.transport|exact End].
    + assert (R:width*rows<=width*opt_leaves t) by now apply Nat.mul_le_mono_l.
      cbn [length Nat.mul];lia.
Qed.

Lemma serial_log_bound multiplier q : Nat.log2_up (Serial.bits multiplier q+2) <=
    (multiplier+3)*NetBits.exponent q.
Proof.
  set (levels:= NetBits.exponent q).
  assert (Pow:forall n,S n<=2^n).
  { induction n;[cbn;lia|rewrite Nat.pow_succ_r';lia]. }
  assert (L:0<levels) by apply NetBits.exponent_pos.
  pose proof (NetBits.ex_bound q) as [_ Q]. fold levels in Q.
  apply Nat.log2_up_le_pow2; [lia|].
  change (q*(multiplier*levels)+2 <= 2^((multiplier+3)*levels)).
  eapply Nat.le_trans with (m:=(multiplier+2)*(q+2)*levels);[nia|].
  eapply Nat.le_trans with (m:=2^(S multiplier)*2^levels*2^levels).
  - apply Nat.mul_le_mono;[apply Nat.mul_le_mono;[pose proof (Pow (S multiplier));lia|exact Q]|].
    pose proof (Pow levels);lia.
  - rewrite <-!Nat.pow_add_r. apply Nat.pow_le_mono_r;nia.
Qed.

(** When a positive fraction of the narrow rows is present at a positive
    fraction of the levels, full-width radix sorting really pays for the
    corresponding leaf visits. No distinctness premise is needed. *)
Theorem padded_batch_log_lower q multiplier width rows ts row_factor level_factor width_factor :
  let levels:=NetBits.exponent q in
  q<=row_factor*rows -> levels<=level_factor*length ts -> levels<=width_factor*width ->
  Forall (fun t => rows<=opt_leaves t) ts ->
  exists d w, batch_paths width ts d w /\
    Serial.bits multiplier q * Nat.log2_up (Serial.bits multiplier q+2) <=
      multiplier*(multiplier+3)*row_factor*level_factor*width_factor*w.
Proof.
  intros levels Rows Levels Widths Active.
  destruct (padded_batch_lower width rows ts Active) as [d [w [Run Visits]]].
  exists d,w;split;[exact Run|].
  pose proof (serial_log_bound multiplier q) as Bits. fold levels in Bits.
  change (Serial.bits multiplier q) with (q*(multiplier*levels)).
  eapply Nat.le_trans with (m:=(row_factor*rows)*(multiplier*(level_factor*length ts))*
      ((multiplier+3)*(width_factor*width))).
  - apply Nat.mul_le_mono.
    + apply Nat.mul_le_mono;[exact Rows|now apply Nat.mul_le_mono_l].
    + eapply Nat.le_trans;[exact Bits|now apply Nat.mul_le_mono_l].
  - replace (row_factor*rows*(multiplier*(level_factor*length ts))*
      ((multiplier+3)*(width_factor*width))) with
      ((multiplier*(multiplier+3)*row_factor*level_factor*width_factor)*(length ts*(width*rows))) by ring.
    now apply Nat.mul_le_mono_l.
Qed.

End PhysicalBatches.

Print Assumptions sort_execution.
Print Assumptions sort_budget_sound.
Print Assumptions stacked_sort_work.
Print Assumptions serial_sort_work.
Print Assumptions sequence_rounds_bound.
Print Assumptions serial_rounds.
Print Assumptions physical_batch_serial_work.
Print Assumptions padded_batch_log_lower.
