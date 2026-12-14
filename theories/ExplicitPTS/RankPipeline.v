From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import PRAMScan PRAMProgram PRAMState MachineRun GroupedRanges
  GroupMachine RadixMachine RangeMachine RankSegments RankBlocks RankQueries RankPorts.
Import ListNotations.

(** Input ports 0--3 hold component IDs, subtree ends, the root event,
    and the full event at each physical record. Levels start at port 8.
    The scalar result at port 7 overwrites the endpoint indices once
    all the per-component queries have finished. *)
Definition schedule h:=let n:=2^h in let cursor:=10+h in
  construct h 0 4 5++[endpoints n 0 1 6;bounds (2*n) n (S h) 6 4 7;
    by_origin h 3 4 8;init n 2 7 cursor]++levels n 8 h++queries n 8 cursor (S h)++[answer_cmd n cursor 7].
Lemma sorts_keep n p q bits z :p<>z->q<>z->Forall (fun c=>destination c<>z) (sorting n p q bits).
Proof.
  intros P Q.
  assert (Scan:forall k, Forall (fun c=>destination c<>z) (scan_commands n q k)).
  { induction k as [|k IH];[apply Forall_nil|]. cbn [scan_commands];apply Forall_app;split;[exact IH|].
    constructor;[exact Q|constructor]. }
  induction bits as [|k IH];[apply Forall_nil|]. cbn [sorting];apply Forall_app;split;[exact IH|].
  unfold partition_pass;constructor;[exact Q|];apply Forall_app;split;[apply Scan|constructor;[exact P|constructor]].
Qed.
Lemma sort_preserves h m z :z<>4 ->z<>5 ->forall i,run (construct h 0 4 5) m z i=m z i.
Proof. intros A B;apply prefix_retained;constructor;[cbn;congruence|apply sorts_keep;congruence]. Qed.
Lemma levels_keep n p k z :p+k<z ->Forall (fun c=>destination c<>z) (levels n p k).
Proof. induction k;intros B;cbn [levels];[constructor|];apply Forall_app;split;[apply IHk;lia|constructor;[cbn [level_command destination];lia|constructor]]. Qed.
Definition state_result h g stop main slots j:=rank_word (done (sorted_slots h g slots) (S h) (start_state h g stop main j)).
Theorem rank_execution h g stop main slots m : let n:=2^h in
  (forall j,j<n ->g j<n) ->(forall j,j<n ->m 0 j=g j) ->(forall j,j<n ->m 1 j=stop j) ->
  (forall i,i<4*n ->m 2 i=word main i) ->(forall i,i<4*n->m 3 i=word slots i) ->
  let cs:=schedule h in (forall j,j<n ->run cs m 7 j=state_result h g stop main slots j) /\Forall legal_stage (history cs m).
Proof.
  intros n G Gr End Main Slots cs;set (sorts:=construct h 0 4 5);set (m0:=run sorts m).
  destruct (grouped_bank h 0 4 5 m g ltac:(discriminate) G Gr) as [Sorted [LS _]];fold n sorts m0 in Sorted,LS.
  set (a:=endpoints n 0 1 6);set (m1:=transition a m0).
  destruct (endpoints_run n 0 1 6 m0) as [LA Keys];fold a m1 in LA,Keys.
  assert (Stored:forall j,j<n->m1 4 j=keys h g j) by (intros j J;unfold m1;rewrite untouched by discriminate;auto).
  set (b:=bounds (2*n) n (S h) 6 4 7);set (m2:=transition b m1).
  destruct (parallel_bounds (2*n) h 6 4 7 m1 g Stored) as [Cuts [LB _]];fold n b m2 in Cuts,LB.
  assert (Cut:forall j,j<2*n ->m2 7 j=bound h g (key_at n g stop j)).
  { intros j J;rewrite Cuts,Keys by auto;unfold key_at;assert (I:j/2<n) by (apply Nat.Div0.div_lt_upper_bound;lia).
    unfold m0,sorts;rewrite !sort_preserves by discriminate;rewrite Gr,End by auto;reflexivity. }
  set (c:=by_origin h 3 4 8);set (m3:=transition c m2).
  destruct (by_origin_run h g 3 4 8 m2 slots) as [LC Blocks].
  { intros j J;unfold m2;rewrite untouched by discriminate;auto. }
  { intros j J;unfold m2,m1,m0,sorts;rewrite !untouched by discriminate;rewrite sort_preserves by discriminate;auto. }
  fold n c m3 in LC,Blocks;set (z:=10+h);set (d:=init n 2 7 z);set (m4:=transition d m3).
  destruct (init_runs h g stop 2 7 z m3 main) as [LD Current].
  { intros i I;unfold m3,m2,m1,m0,sorts;rewrite !untouched by discriminate;rewrite sort_preserves by discriminate;auto. }
  { intros i I;unfold m3;rewrite untouched by discriminate;auto. }
  fold n d m4 in LD,Current;set (f:=sorted_slots h g slots);set (state:=start_state h g stop main) in Current.
  assert (O:outside n f).
  { intros i I;unfold f,sorted_slots;fold n;now rewrite (proj2 (Nat.ltb_ge _ _) I). }
  assert (B0:RankBlocks.agrees n m4 8 f).
  { intros i I;unfold m4;rewrite untouched;[apply Blocks;auto|change (8<>10+h);lia]. }
  set (ls:=levels n 8 h);set (m5:=run ls m4).
  destruct (build_levels n 8 h m4 f O B0) as [All [LE _]];fold ls m5 in All,LE.
  assert (Loaded:current n m5 z state).
  { intros i I;unfold m5,ls;rewrite prefix_retained by (apply levels_keep;unfold z;lia);apply Current,I. }
  set (qs:=queries n 8 z (S h));set (m6:=run qs m5).
  destruct (run_queries n 8 z (S h) f ltac:(unfold z;lia) m5 state ltac:(intros j J;apply All;lia) Loaded
    ltac:(intros;apply start_valid)) as [Res [LQ _]];fold qs m6 in Res,LQ.
  set (e:=answer_cmd n z 7);destruct (answer_runs n z 7 m6 (fun j=>done f (S h) (state j)) Res) as [LF Out].
  unfold cs,schedule;fold n z sorts a b c d ls qs e;rewrite run_app,history_app;fold m0;cbn [List.app run history];
    fold m1 m2 m3 m4;rewrite !run_app,!history_app;fold m5 m6;cbn [run history];split;[exact Out|].
  apply Forall_app;split;[exact LS|];repeat (apply Forall_cons;[assumption|]);apply Forall_app;split;[exact LE|];apply Forall_app;split;[exact LQ|now constructor].
Qed.
