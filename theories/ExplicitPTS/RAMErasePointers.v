From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RecordRequests RAMFrameLanes RAMScopeFields RAMErasePacking RAMEraseStorage
  RAMEraseScan PRAMScan PRAMProgram PRAMState PRAMRows RadixMachine GroupedRanges.
Import ListNotations.

Definition safe_slot xs (upper:bool) i:=if valid xs i then (if upper then last_slot xs i else first_slot xs i) else capacity xs.
Definition term_bit:=andE (negE (ltE (Var KeyReg) (Const 16))) (ltE (Var KeyReg) (Const 24)).
Definition safe_cmd xs tagsrc slots dst:=Command (length xs) tagsrc slots dst
  (Assign KeyReg (ReadAt LeftBank Lane) (Publish Lane (Select term_bit (ReadAt RightBank Lane) (Const (capacity xs))))).
Lemma is_term xs i:Nat.b2n (valid xs i)=
  if negb (tags xs i <?16) && (tags xs i <?24) then 1 else 0.
Proof. unfold valid,tag_at,tags;destruct (nth_error xs i) as [[[t|] stop]|];[destruct t| |];reflexivity. Qed.
Lemma safe_effect xs (upper:bool) tp bp dst m:agrees (length xs) (m tp) (tags xs) ->
  agrees (length xs) (m bp) (if upper then last_slot xs else first_slot xs) ->
  let c:=safe_cmd xs tp bp dst in agrees (length xs) (transition c m dst) (safe_slot xs upper) /\
  legal_stage (as_stage c m) /\stage_work (as_stage c m)<=24*length xs /\stage_span (as_stage c m)<=24.
Proof.
  intros T B c;destruct (command_lane c m ltac:(intros;reflexivity)) as [L D].
  split;[|split;[exact L|]].
  - intros i I;change (transition c m (destination c) i=safe_slot xs upper i);rewrite (D i I).
    cbn [c safe_cmd lane_program incoming execute snd eval term_bit negE andE eqE ltE calculate setreg left_port right_port banks];
      rewrite T,B by assumption;unfold safe_slot;pose proof (is_term xs i) as K;
      destruct (tags xs i <?16),(tags xs i <?24),(valid xs i);cbn in K;try discriminate;now destruct upper.
  - rewrite Nat.mul_comm;apply uniform_blocks;cbn [c safe_cmd lane_program term_bit negE andE eqE ltE budget expression_bound Nat.add];lia.
Qed.
Definition acc_cmd (xs:list record) sp pp dst:=Command (length xs) sp pp dst (Publish Lane (beforeE (ReadAt LeftBank Lane))).
Lemma safe_acc xs upper sp pp dst m :agrees (length xs) (m sp) (safe_slot xs upper) ->
  agrees (capacity xs) (m pp) (scanned xs) ->
  let c:=acc_cmd xs sp pp dst in agrees (length xs) (transition c m dst) (fun i=>starts xs (safe_slot xs upper i)) /\
  legal_stage (as_stage c m) /\stage_work (as_stage c m)<=12*length xs /\stage_span (as_stage c m)<=12.
Proof.
  intros S P c;destruct (command_lane c m ltac:(intros;reflexivity)) as [L D].
  split;[|split;[exact L|]].
  - intros i I;change (transition c m (destination c) i=starts xs (safe_slot xs upper i));rewrite (D i I).
    cbn [c acc_cmd lane_program execute snd];rewrite before_value with (v:=m sp i) by reflexivity.
    cbn [c acc_cmd incoming right_port banks];rewrite S by assumption.
    set (q:=safe_slot xs upper i);assert (B:q<=capacity xs).
    { unfold q,safe_slot;destruct (valid xs i);[destruct upper;apply (proj2 (proj1 (bound_spec _ _ _)))|lia]. }
    destruct q;[reflexivity|cbn [before];apply P;lia].
  - rewrite Nat.mul_comm;apply uniform_blocks;cbn [c acc_cmd lane_program beforeE eqE minusE budget expression_bound Nat.add];lia.
Qed.
Lemma start_position xs i : starts xs (safe_slot xs false i)=position xs i.
Proof. unfold safe_slot,position;now destruct (valid xs i). Qed.
Definition diff_cmd (xs:list record) lo hi dst:=Command (length xs) lo hi dst
  (Publish Lane (minusE (ReadAt RightBank Lane) (ReadAt LeftBank Lane))).
Definition difference xs i:=starts xs (safe_slot xs true i)-position xs i.
Lemma diff_effect xs lo hi dst m :agrees (length xs) (m lo) (position xs) ->
  agrees (length xs) (m hi) (fun i=>starts xs (safe_slot xs true i)) ->
  let c:=diff_cmd xs lo hi dst in agrees (length xs) (transition c m dst) (difference xs) /\
  legal_stage (as_stage c m) /\stage_work (as_stage c m)<=8*length xs /\stage_span (as_stage c m)<=8.
Proof.
  intros A B c;destruct (command_lane c m ltac:(intros;reflexivity)) as [L D].
  split;[|split;[exact L|]].
  - intros i I;change (transition c m (destination c) i=difference xs i);rewrite (D i I).
    cbn [c diff_cmd lane_program incoming execute snd eval minusE calculate left_port right_port banks];unfold difference;now rewrite A,B by assumption.
  - rewrite Nat.mul_comm;apply uniform_blocks;cbn [c diff_cmd lane_program budget expression_bound minusE Nat.add];lia.
Qed.
Definition extent_cmd (xs:list record) tp dp dst:=Command (length xs) tp dp dst
  (Assign KeyReg (ReadAt LeftBank Lane) (Publish Lane (Select term_bit (ReadAt RightBank Lane) (Const 1)))).
Lemma extent_effect xs tp dp dst m:agrees (length xs) (m tp) (tags xs) ->agrees (length xs) (m dp) (difference xs) ->
  let c:=extent_cmd xs tp dp dst in agrees (length xs) (transition c m dst) (extent xs) /\
  legal_stage (as_stage c m) /\stage_work (as_stage c m)<=24*length xs /\stage_span (as_stage c m)<=24.
Proof.
  intros T A c;destruct (command_lane c m ltac:(intros;reflexivity)) as [L D].
  split;[|split;[exact L|]].
  - intros i I;change (transition c m (destination c) i=extent xs i);rewrite (D i I).
    cbn [c extent_cmd lane_program incoming execute snd eval term_bit negE andE eqE ltE calculate setreg left_port right_port banks];
      rewrite T,A by assumption;unfold extent,difference,safe_slot;pose proof (is_term xs i) as K;
      destruct (tags xs i <?16),(tags xs i <?24),(valid xs i);cbn in K;try discriminate;reflexivity.
  - rewrite Nat.mul_comm;apply uniform_blocks;cbn [c extent_cmd lane_program term_bit negE andE eqE ltE budget expression_bound Nat.add];lia.
Qed.
