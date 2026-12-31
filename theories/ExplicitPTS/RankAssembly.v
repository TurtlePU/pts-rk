From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RAMFrameLanes RAMParents RAMAncestors RecordCodec RecordRequests FileBindings
  ParallelJudgments ParallelRanks RankLayout IndexedRanks PhysicalHeads RankSegments RankBlocks HeadProgram HeadColumns
  PRAMScan PRAMProgram PRAMState MachineRun BankLayout.
Import ListNotations.

(** The two rank-summary banks contain the same four fields except for
    the close event at a product's second child. Padding is an ordinary
    failed number and a zero group, and never enters a real rank interval. *)
Definition opened_at (m:store) p:=m 1 p=?opcode ePi.
Definition close_at (m:store) p:=(0<?p) && opened_at m (m 40 p) && negb (p=?S (m 40 p)).
Definition start_at (m:store) p:=if opened_at m p then single down else
  match m 101 p with 0=>single (number None)|S k=>single (number (Some k)) end.
Definition event_at (m:store) p:=if close_at m p then join (single up) (start_at m p) else start_at m p.
Definition close_cmd cap:=let p:=ReadAt LeftBank Lane in
  Command cap 40 1 102 (Publish Lane (Select Lane
   (Select (eqE (ReadAt RightBank p) (Const (opcode ePi))) (eqE (eqE Lane (plusE p (Const 1))) (Const 0)) (Const 0))
   (Const 0))).
Definition main_cmd cap:=let o:=eqE (ReadAt LeftBank quotient) (Const (opcode ePi)) in let v:=ReadAt RightBank quotient in
  Command (4*cap) 1 101 202 (Publish Lane (choose4 remainder o (Const 0) (Select o (Const 0) v)
                     (Select o (Const 0) (eqE v (Const 0))))).
Definition slot_cmd cap:=Command (4*cap) 202 102 203 (Publish Lane (Select (eqE remainder (Const 1)) (ReadAt RightBank quotient) (ReadAt LeftBank Lane))).
Lemma closed_rows cap m : let c:=close_cmd cap in legal_stage (as_stage c m) /\forall p,p<cap->transition c m 102 p=Nat.b2n (close_at m p).
Proof.
  intro c;destruct (command_lane c m ltac:(intros;reflexivity)) as [L A];split;auto;intros i I.
  change (transition c m (destination c) i=Nat.b2n (close_at m i));rewrite (A _ I).
  cbn [c close_cmd lane_program incoming execute snd eval eqE plusE calculate left_port right_port banks];unfold close_at,opened_at.
  rewrite Nat.add_1_r;destruct i as [|i];[reflexivity|];cbn [Nat.eqb Nat.ltb].
  destruct (m 1 (m 40 (S i))=?opcode ePi), (i=?m 40 (S i));reflexivity.
Qed.
Lemma main_rows cap m :let c:=main_cmd cap in legal_stage (as_stage c m) /\forall i,i<4*cap->transition c m 202 i=word (start_at m) i.
Proof.
  intro c;destruct (command_lane c m ltac:(intros;reflexivity)) as [L A];split;auto;intros i I.
  change (transition c m (destination c) i=word (start_at m) i);rewrite (A _ I);unfold c,main_cmd;cbn [lane_program execute snd].
  rewrite choose_value,remainder_eval;unfold word,start_at,opened_at;set (p:=i/4);set (z:=i mod 4).
  assert (Z:z<4) by (apply Nat.mod_upper_bound;lia).
  destruct z as [|[|[|[|z]]]];try lia;cbn [eqE eval calculate incoming left_port right_port banks];rewrite ?quotient_eval;fold p;
    cbn [incoming left_port right_port banks];destruct (m 1 p=?opcode ePi),(m 101 p);reflexivity.
Qed.
Lemma slot_rows cap m base : (forall i,i<4*cap->m 202 i=word (start_at base) i) ->
  (forall p,p<cap->m 102 p=Nat.b2n (close_at base p)) ->
  let c:=slot_cmd cap in legal_stage (as_stage c m) /\forall i,i<4*cap->transition c m 203 i=word (event_at base) i.
Proof.
  intros Words Close c;destruct (command_lane c m ltac:(intros;reflexivity)) as [L A];split;auto;intros i I.
  change (transition c m (destination c) i=word (event_at base) i);rewrite (A _ I).
  cbn [c slot_cmd lane_program execute snd eqE eval calculate incoming left_port right_port banks];rewrite remainder_eval,quotient_eval.
  set (p:=i/4);assert (P:p<cap) by (apply Nat.Div0.div_lt_upper_bound;lia);rewrite (Close _ P),Words by auto.
  unfold word,event_at;fold p;assert (Z:i mod 4<4) by (apply Nat.mod_upper_bound;lia).
  unfold start_at;destruct (opened_at base p),(base 101 p) as [|k],(close_at base p);
    destruct (i mod 4) as [|[|[|[|z]]]];try lia;cbn [get single join closed opened peak failed shift Nat.max Nat.eqb Nat.b2n];auto with arith.
Qed.
Definition blocks cap:=[close_cmd cap;main_cmd cap;slot_cmd cap].
Lemma block_rows cap m:let cs:=blocks cap in let s:=run cs m in Forall legal_stage (history cs m) /\
  (forall i,i<4*cap->s 202 i=word (start_at m) i) /\(forall i,i<4*cap->s 203 i=word (event_at m) i) /\
  forall p,p<>102->p<>202->p<>203->forall i,s p i=m p i.
Proof.
  intros cs s;set (z:=transition (close_cmd cap) m);set (t:=transition (main_cmd cap) z).
  destruct (closed_rows cap m) as [L C];fold z in C;destruct (main_rows cap z) as [V Main];fold t in Main.
  assert (M:forall i,i<4*cap->t 202 i=word (start_at m) i).
  { intros i I;rewrite Main by auto;unfold word,start_at,opened_at,z;rewrite !untouched by discriminate;reflexivity. }
  assert (K:forall p,p<cap->t 102 p=Nat.b2n (close_at m p)) by (intros;unfold t;rewrite untouched by discriminate;auto).
  destruct (slot_rows cap t m M K) as [W B];unfold s,cs,blocks;cbn [history run];fold z t.
  split;[constructor;[exact L|constructor;[exact V|constructor;[exact W|constructor]]]|];split;[intros;rewrite untouched by discriminate;auto|].
  split;auto;intros p D E F i;unfold t,z;rewrite !untouched by assumption;reflexivity.
Qed.
Lemma block_matches xs k m :HeadColumns.supplies xs m ->
  (forall p,p<length xs->m 40 p=parents xs p) ->(forall p,p<length xs->m 101 p=encode (rank_before xs (file_indices xs k) p)) ->
  forall p,p<length xs->start_at m p=single (main xs (rank_before xs (file_indices xs k)) p) /\
    event_at m p=slot xs (rank_before xs (file_indices xs k)) p.
Proof.
  intros V P H p I;assert (O:forall i,i<length xs->opened_at m i=is_product xs i)
    by (intros i J;unfold opened_at,is_product;apply f_equal2;[apply (V HeadProgram.op i J)|reflexivity]).
  assert (A:start_at m p=single (main xs (rank_before xs (file_indices xs k)) p))
    by (unfold start_at,main;rewrite O,H by auto;destruct (is_product xs p),(rank_before xs (file_indices xs k) p);reflexivity).
  split;auto;unfold event_at,slot,close_at,closer;rewrite A,(P _ I),(O (parents xs p)) by (pose proof (parent_in_range xs p);lia);reflexivity.
Qed.
Lemma block_charge cap :effort (blocks cap)<=300*cap /\time (blocks cap)<=300.
Proof. unfold blocks,close_cmd,main_cmd,slot_cmd;cbn [effort time budget expression_bound width lane_program choose4 quotient remainder quadruple eqE minusE plusE Nat.max Nat.add];lia. Qed.
