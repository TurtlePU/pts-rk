From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RAMFrameLanes RAMAncestors RAMParents PRAMScan PRAMProgram PRAMState
  RecordRequests RAMEraseRegion RAMEraseWords RAMErasePacking RAMEraseStorage GroupedRanges GroupMachine
  RadixMachine RangeMachine BankLayout PRAMRows PRAMNames Routing SortingNetwork.
Import ListNotations.

(** The stable sorted key has the physical record address in its low
    bits. The extraction below uses the instruction set's single-bit
    halving operation. Its span is linear in the address word width. *)
Fixpoint quotient h a:=match h with 0=>a|S k=>Half (quotient k a) end.
Lemma quotient_eval h m i r a : eval m i r (quotient h a)=eval m i r a/2^h.
Proof.
  induction h;[change (eval m i r a=eval m i r a/1);now rewrite Nat.div_1_r|].
  cbn [quotient eval];rewrite IHh,Nat.Div0.div_div by (try apply Nat.pow_nonzero;lia).
  rewrite Nat.pow_succ_r',Nat.mul_comm;reflexivity.
Qed.
Lemma quotient_budget h a:expression_bound (quotient h a)=h+expression_bound a.
Proof. induction h;cbn [quotient expression_bound];lia. Qed.
Definition original_code h:=let key:=ReadAt LeftBank Lane in
  Publish Lane (minusE key (Calc Times (Const (2^h)) (quotient h key))).
Definition original_cmd h src dst:=Command (2^h) src src dst (original_code h).
Lemma originals h grp src dst m:agrees (2^h) (m src) (keys h grp) ->
  let c:=original_cmd h src dst in legal_stage (as_stage c m) /\
  agrees (2^h) (transition c m dst) (read (order h grp)) /\
  stage_work (as_stage c m)<=2^h*(12+h) /\ stage_span (as_stage c m)<=12+h.
Proof.
  intros K c;destruct (command_lane c m ltac:(intros;reflexivity)) as [L D];split;auto;split.
  - intros i I;change (transition c m (destination c) i=read (order h grp) i);rewrite (D i I).
    cbn [c original_cmd original_code lane_program incoming execute snd minusE eval calculate banks left_port].
    rewrite quotient_eval;change (m src i-2^h*(m src i/2^h)=read (order h grp) i);rewrite K by auto.
    unfold keys,key;set (p:=read (order h grp) i);pose proof (origin_range h grp i I) as B;fold p in B.
    assert (P:2^h<>0) by (apply Nat.pow_nonzero;lia).
    rewrite (Nat.add_comm (grp p*2^h) p),Nat.div_add by lia;rewrite Nat.div_small by lia;nia.
  - apply uniform_blocks;cbn [c original_cmd original_code lane_program budget expression_bound minusE]; rewrite quotient_budget;cbn;lia.
Qed.
Definition physical_orders xs m src dst scratch :agrees (capacity xs) (m src) (group xs) -> dst<>scratch ->
  let h:=rounds xs in let cs:=GroupMachine.construct h src dst scratch in
  agrees (capacity xs) (run cs m dst) (keys h (group xs))/\Forall legal_stage (history cs m)/\
  work (history cs m)<=capacity xs*(10+(h+h)*(40+16*scan_depth (capacity xs)))/\
  span (history cs m)<=10+(h+h)*(40+16*scan_depth (capacity xs)).
Proof. intros A K h cs;apply grouped_bank;auto;intros i I;unfold group;destruct (i <? length xs);pose proof (RAMEraseRegion.owner_le xs i);lia. Qed.

Definition width_code n:=
  let p:=ReadAt LeftBank Lane in let t:=ReadAt RightBank p in Publish Lane
   (Select (ltE p (Const n)) (Select (eqE t (Const (opcode (eUse 0)))) (Const 2)
     (Select (ltE t (Const (opcode (eSort 0)))) (Const 0) (ltE t (Const (opcode eCast))))) (Const 0)).
Definition width_cmd xs src tag_dst dst:=Command (capacity xs) src tag_dst dst (width_code (length xs)).
Definition packet_width xs i:=length (RAMErasePacking.fetch xs (cells_at xs) (origin xs i)).
Lemma widths_effect xs src tag_dst dst m :
  agrees (capacity xs) (m src) (origin xs) ->agrees (length xs) (m tag_dst) (tags xs) ->
  let c:=width_cmd xs src tag_dst dst in legal_stage (as_stage c m) /\agrees (capacity xs) (transition c m dst) (packet_width xs) /\
  stage_work (as_stage c m)<=40*capacity xs /\stage_span (as_stage c m)<=40.
Proof.
  intros O T c;destruct (command_lane c m ltac:(intros;reflexivity)) as [L D];split;auto;split.
  - intros i I;change (transition c m (destination c) i=packet_width xs i);rewrite (D i I).
    cbn [c width_cmd width_code lane_program incoming execute snd ltE eqE eval calculate banks left_port right_port];rewrite O by auto.
    unfold packet_width,RAMErasePacking.fetch,tag_at;
    destruct (Nat.ltb_spec0 (origin xs i) (length xs)).
    + rewrite T by assumption;unfold tags;destruct (nth_error xs (origin xs i)) as [[[t|] stop]|];try destruct t;reflexivity.
    + rewrite (proj2 (nth_error_None xs (origin xs i)) ltac:(lia));reflexivity.
  - destruct (uniform_blocks c m 40 ltac:(cbn [c width_cmd width_code lane_program budget expression_bound Nat.max Nat.add ltE eqE];lia)).
    cbn [c width_cmd width] in *;nia.
Qed.
Definition starts xs:=PRAMScan.prefix (packet_width xs).
Lemma starts_correct xs j: starts xs j=prefix_at xs j.
Proof. reflexivity. Qed.
Definition scanned xs i:=starts xs (S i).
Lemma offset_scan xs port m:agrees (capacity xs) (m port) (packet_width xs) ->
  let n:=capacity xs in let k:=scan_depth n in let cs:=scan_commands n port k in
  agrees n (run cs m port) (scanned xs)/\Forall legal_stage (history cs m)/\
  work (history cs m)<=16*n*k /\span (history cs m)<=16*k.
Proof.
  intros W n k cs;destruct (scan_linked n port k m) as [V [L B]];split;[|auto].
  intros i I;unfold cs;rewrite (V i I);unfold k;rewrite scan_inclusive by auto;apply prefix_agrees;intros;apply W;lia.
Qed.

Definition boundary_key xs (upper:bool) i:=group xs i*capacity xs + (if upper then ends xs i else i).
Definition boundary_command xs groups stop dst (upper:bool):=Command (length xs) groups stop dst
  (Publish Lane (plusE (Calc Times (ReadAt LeftBank Lane) (Const (capacity xs)))
                     (if upper then ReadAt RightBank Lane else Lane))).
Lemma boundary_formed xs groups stop dst upper m : agrees (length xs) (m groups) (group xs) ->
  agrees (length xs) (m stop) (ends xs) -> let c:=boundary_command xs groups stop dst upper in
  legal_stage (as_stage c m) /\agrees (length xs) (transition c m dst) (boundary_key xs upper) /\
  stage_work (as_stage c m)<=12*length xs /\stage_span (as_stage c m)<=12.
Proof.
  intros G E c;destruct (command_lane c m ltac:(intros;reflexivity)) as [L D];split;[exact L|];split.
  - intros i I;change (transition c m (destination c) i=boundary_key xs upper i);rewrite (D i I).
    destruct upper;cbn [c boundary_command lane_program incoming execute eval fst snd plusE calculate banks left_port right_port boundary_key];
      rewrite G by assumption;rewrite ?E by assumption;reflexivity.
  - destruct upper;destruct (uniform_blocks c m 12 ltac:(cbn [c boundary_command lane_program budget expression_bound plusE Nat.add];lia));
     cbn [c boundary_command width] in *;nia.
Qed.

Lemma boundary_found xs upper qp kp dst m :
  agrees (length xs) (m qp) (boundary_key xs upper) ->
  agrees (capacity xs) (m kp) (keys (rounds xs) (group xs)) ->
  let q:=length xs in let h:=rounds xs in let c:=bounds q (capacity xs) (S h) qp kp dst in
  agrees q (transition c m dst) (if upper then last_slot xs else first_slot xs) /\
  legal_stage (as_stage c m) /\stage_work (as_stage c m)<=50*q*(h+2) /\stage_span (as_stage c m)<=50*(h+2).
Proof.
  intros Q K q h c;destruct (parallel_bounds q h qp kp dst m (group xs) K) as [A B].
  split;[|exact B];intros i I;transitivity (bound h (group xs) (m qp i));[exact (A i I)|].
  rewrite Q by assumption;now destruct upper.
Qed.
Definition before_slot xs (upper:bool) i:=starts xs (if upper then last_slot xs i else first_slot xs i).
Definition boundary_offset (xs:list record) qp pp dst:=Command (length xs) qp pp dst (Publish Lane (beforeE (ReadAt LeftBank Lane))).
Lemma boundary_offset_effect xs (upper:bool) qp pp dst m:
  agrees (length xs) (m qp) (if upper then last_slot xs else first_slot xs) ->
  agrees (capacity xs) (m pp) (scanned xs) -> let c:=boundary_offset xs qp pp dst in
  agrees (length xs) (transition c m dst) (before_slot xs upper) /\legal_stage (as_stage c m) /\
  stage_work (as_stage c m)<=12*length xs /\stage_span (as_stage c m)<=12.
Proof.
  intros Q P c;destruct (command_lane c m ltac:(intros;reflexivity)) as [L D].
  split;[|split;[exact L|]].
  - intros i I;change (transition c m (destination c) i=before_slot xs upper i);rewrite (D i I).
    cbn [c boundary_offset lane_program execute snd];rewrite before_value with (v:=m qp i) by reflexivity.
    cbn [c boundary_offset incoming right_port banks];rewrite Q by assumption.
    unfold before_slot;destruct upper;[set (b:=last_slot xs i)|set (b:=first_slot xs i)].
    all: assert (B:b<=capacity xs) by (unfold b,last_slot,first_slot,boundary;
      exact (proj2 (proj1 (bound_spec _ _ _)))).
    all: destruct b as [|j];[reflexivity|cbn [before];apply P;lia].
  - destruct (uniform_blocks c m 12 ltac:(cbn [c boundary_offset lane_program beforeE budget expression_bound eqE minusE Nat.add];lia));
     cbn [c boundary_offset width] in *;nia.
Qed.
