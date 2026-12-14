From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RecordRequests RAMFrameLanes RAMScopeFields RecordCodec RAMEraseWords RAMErasePacking RAMEraseStorage
  RAMEraseScan RAMEraseGather PRAMScan PRAMProgram PRAMState PRAMRows PRAMNames GroupMachine RadixMachine ClosedTarget Intervals.
Import ListNotations.

(** Each physical record contributes at most two words. Primary and
    secondary words are computed by independent lanes from the record's
    opcode and payload, its lexical depth, or its erased subtree extent. *)
Inductive field:=tokens|depths|sizes.
Definition pair_value f xs i k:=match f with
  |tokens=>token_word (fst (nth k (fetch xs (cells_at xs) i) (rank_token 0,0)))
  |depths=>snd (nth k (fetch xs (cells_at xs) i) (rank_token 0,0))
  |sizes=>nth k (fetch xs (width_packet xs) i) 1 end.
Definition field_input f xs i:=match f with
  |tokens=>match tag_at xs i with Some t=>argument t|None=>0 end
  |depths=>current_h xs i
  |sizes=>extent xs i end.
Definition pad f:=match f with sizes=>1|_=>0 end.
Definition tag_is k:=eqE (Var KeyReg) (Const k).
Definition primary:=andE (negE (ltE (Var KeyReg) (Const 16)))
                          (ltE (Var KeyReg) (Const 22)).
Definition encode_token:=
  let a:=Calc Times (Const 4) (Var PivotReg) in
  Select (tag_is 16) a (Select (tag_is 17) (plusE a (Const 2))
    (Select (tag_is 18) (plusE a (Const 1)) (Select (tag_is 19) (Const 3)
      (Select (tag_is 20) (Const 7) (Select (tag_is 21) (Const 11)
       (Select (tag_is 23) (Const 11) (Const 0))))))).
Definition packet_expr f secondary:=match f with
  |tokens=> Select secondary (Select (tag_is 23) (plusE (Calc Times (Const 4) (Var PivotReg)) (Const 1)) (Const 0)) encode_token
  |depths=> Select (tag_is 23) (Var PivotReg) (Select secondary (Const 0) (Select primary (Var PivotReg) (Const 0)))
  |sizes=> Select secondary (Const 1) (Select (tag_is 23) (Var PivotReg) (Select primary (Var PivotReg) (Const 1))) end.
Definition record_cmd (xs:list record) f tagsrc input dst:=Command (2*length xs) tagsrc input dst
  (Assign KeyReg (ReadAt LeftBank (Half Lane)) (Assign PivotReg (ReadAt RightBank (Half Lane))
   (Publish Lane (packet_expr f (Calc Bit Lane (Const 0)))))).
Definition record_pairs f xs k:=pair_value f xs (k/2) (k mod 2).
Lemma low_bit k:Nat.b2n (Nat.testbit k 0)=k mod 2.
Proof.
  rewrite Nat.testbit_spec';cbn [Nat.pow];rewrite Nat.div_1_r;pose proof (Nat.mod_upper_bound k 2 ltac:(lia));
    destruct (k mod 2) as [|[|b]];cbn;lia.
Qed.
Lemma record_effect xs f tagsrc input dst m :
  agrees (length xs) (m tagsrc) (tags xs) -> agrees (length xs) (m input) (field_input f xs) ->
  let c:=record_cmd xs f tagsrc input dst in agrees (2*length xs) (transition c m dst) (record_pairs f xs) /\
  legal_stage (as_stage c m) /\stage_work (as_stage c m)<=120*(2*length xs) /\stage_span (as_stage c m)<=120.
Proof.
  intros T V c;destruct (command_lane c m ltac:(intros;reflexivity)) as [L D].
  split;[|split;[exact L|]].
  - intros j J;change (transition c m (destination c) j=record_pairs f xs j);rewrite (D j J).
    assert (Q:j/2<length xs) by (apply Nat.Div0.div_lt_upper_bound;lia).
    cbn [c record_cmd lane_program incoming execute snd eval calculate left_port right_port banks];rewrite T,V by assumption.
    unfold record_pairs,pair_value,field_input,fetch,tags,tag_at;
      destruct (nth_error xs (j/2)) as [[[t|] stop]|] eqn:E;
      destruct f;cbn [packet_expr encode_token primary negE andE tag_is execute eval eqE ltE plusE calculate setreg];
      rewrite low_bit;
      pose proof (Nat.mod_upper_bound j 2 ltac:(lia));
      destruct (j mod 2) as [|[|z]];try lia;try destruct t;reflexivity.
  - rewrite (Nat.mul_comm 120 (2*length xs));apply uniform_blocks.
    unfold c,record_cmd;destruct f;vm_compute;lia.
Qed.
Lemma empty_pair xs f p b : length xs<=p ->pair_value f xs p b=pad f.
Proof.
  intro P;unfold pair_value,fetch,tag_at;rewrite (proj2 (nth_error_None _ _) P);
    destruct f,b;reflexivity.
Qed.
Definition reorder xs f op pairs dst:=let p:=ReadAt LeftBank (Half Lane) in Command (2*capacity xs) op pairs dst
  (Publish Lane (Select (ltE p (Const (length xs)))
    (ReadAt RightBank (plusE (Calc Times (Const 2) p) (Calc Bit Lane (Const 0)))) (Const (pad f)))).
Definition sorted_pairs f xs k:=pair_value f xs (origin xs (k/2)) (k mod 2).
Lemma reorder_effect xs f op pairs dst m :agrees (capacity xs) (m op) (origin xs) ->
  agrees (2*length xs) (m pairs) (record_pairs f xs) ->
  let c:=reorder xs f op pairs dst in agrees (2*capacity xs) (transition c m dst) (sorted_pairs f xs) /\
  legal_stage (as_stage c m) /\stage_work (as_stage c m)<=24*(2*capacity xs) /\stage_span (as_stage c m)<=24.
Proof.
  intros O P c;destruct (command_lane c m ltac:(intros;reflexivity)) as [L D].
  split;[|split;[exact L|]].
  - intros j J;change (transition c m (destination c) j=sorted_pairs f xs j);rewrite (D j J).
    cbn [c reorder lane_program incoming execute snd eval calculate ltE plusE left_port right_port banks];rewrite O by (apply Nat.Div0.div_lt_upper_bound;lia).
    rewrite low_bit;unfold sorted_pairs;set (p:=origin xs (j/2));set (b:=j mod 2).
    pose proof (Nat.mod_upper_bound j 2 ltac:(lia));fold b in H;destruct (Nat.ltb_spec0 p (length xs)) as [K|K];cbn [Nat.eqb Nat.b2n].
    + rewrite P by lia;unfold record_pairs;replace (2*p+b) with (b+p*2) by lia;rewrite Nat.div_add,Nat.Div0.mod_add by lia;
        rewrite Nat.mod_small,Nat.div_small by lia;reflexivity.
    + symmetry;apply empty_pair;lia.
  - rewrite Nat.mul_comm;apply uniform_blocks.
    cbn [c reorder lane_program budget expression_bound plusE ltE Nat.add];lia.
Qed.
Definition dense_field f xs j:=match f with
  |tokens=>token_word (fst (nth j (cell_data xs++[(rank_token 0,0)]) (rank_token 0,0)))
  |depths=>snd (nth j (cell_data xs++[(rank_token 0,0)]) (rank_token 0,0))
  |sizes=>nth j (blocks xs (width_packet xs) 0 (capacity xs)++[1]) 1 end.
Theorem dense_field_effect xs f qn ap pairs dst m:
  agrees qn (m ap) (address xs) ->agrees (2*capacity xs) (m pairs) (sorted_pairs f xs) ->
  let c:=select_cmd xs qn ap pairs dst (pad f) in
  agrees qn (transition c m dst) (dense_field f xs) /\legal_stage (as_stage c m) /\
  stage_work (as_stage c m)<=12*qn /\stage_span (as_stage c m)<=12.
Proof.
  intros A P;destruct f;[apply (RAMEraseGather.column_effect xs (cells_at xs) (fun u=>token_word (fst u)) (rank_token 0,0))
    |apply (RAMEraseGather.column_effect xs (cells_at xs) snd (rank_token 0,0))
    |apply (RAMEraseGather.column_effect xs (width_packet xs) (fun x=>x) 1)];try assumption;try reflexivity.
  all: try solve [intro i;unfold packet_width,fetch;destruct (tag_at xs (origin xs i)) as [t|];[destruct t|];reflexivity].
  all: try exact P.
Qed.

Lemma default_suffix {A} (xs:list A) d n j : nth j (xs++d::repeat d n) d=nth j (xs++[d]) d.
Proof. destruct (Nat.lt_ge_cases j (length xs));[now rewrite !app_nth1 by assumption|].
 rewrite !app_nth2 by assumption;destruct (j-length xs) as [|k];[reflexivity|cbn [nth];rewrite nth_repeat;now destruct k]. Qed.
Lemma materialized f xs j :dense_field f xs j=match f with
 |tokens=>token_word (fst (nth j (cells xs) (rank_token 0,0)))
 |depths=>snd (nth j (cells xs) (rank_token 0,0))
 |sizes=>nth j (RAMEraseStorage.widths xs) 1 end.
Proof. destruct f;unfold dense_field,cells,RAMEraseStorage.widths;now rewrite default_suffix. Qed.
