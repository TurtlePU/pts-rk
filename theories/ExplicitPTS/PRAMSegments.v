From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import PRAMScan PRAMProgram PRAMState MachineRun PRAMPacking.
Import ListNotations.

(** All rows share the same doubling commands. The offset bank produced
    by [PRAMPacking.program] prevents every read across a row boundary.
    The number of commands depends only on the physical lane capacity. *)
Definition code distance:=Publish Lane
  (Select (ltE (ReadAt LeftBank Lane) (Const distance)) (ReadAt RightBank Lane)
       (plusE (ReadAt RightBank Lane) (ReadAt RightBank (minusE Lane (Const distance))))).
Definition round cap r:=Command cap 2 3 3 (code (2^r)).
Fixpoint scans cap k:=match k with 0=>[]|S r=>scans cap r++[round cap r] end.
Lemma interval_run cap sizes n input m:
 (forall row k,row<n->k<sizes row->m 2 (prefix sizes row+k)=k /\m 3 (prefix sizes row+k)=input row k)->
 prefix sizes n<=cap->forall iterations,
 let cs:=scans cap iterations in let final:=run cs m in
 (forall row k,row<n->k<sizes row->final 2 (prefix sizes row+k)=k /\final 3 (prefix sizes row+k)=scan (input row) iterations k) /\
 Forall legal_stage (history cs m) /\effort cs<=16*cap*iterations /\time cs<=16*iterations.
Proof.
  intros P Size iter;induction iter as [|r IH];intros cs final;[split;[exact P|cbn;split;[constructor|lia]]|].
  destruct IH as [Val [Leg [B T]]];set (old:=run (scans cap r) m);set (c:=round cap r);fold old in Val.
  destruct (command_lane c old ltac:(intros;reflexivity)) as [L A].
  unfold final,cs;cbn [scans];rewrite run_app,history_app;fold old c;cbn [history run].
  split.
  - intros row k I K;destruct (Val _ _ I K) as [Off V];assert (Lane:prefix sizes row+k<cap) by
      (pose proof (prefix_mono sizes (S row) n ltac:(lia));cbn [prefix] in H;lia).
    split;[unfold c;rewrite untouched by discriminate;exact Off|].
    change (transition c old (destination c) (prefix sizes row+k)=scan (input row) (S r) k).
    rewrite (A _ Lane);cbn [c round incoming left_port right_port code lane_program execute eval calculate ltE plusE minusE banks snd].
    rewrite Off,V;cbn [scan];unfold scan_round;destruct (Nat.ltb_spec k (2^r)) as [Z|Z],(Nat.leb_spec (2^r) k);try lia;cbn [Nat.b2n Nat.eqb];auto.
    replace (prefix sizes row+k-2^r) with (prefix sizes row+(k-2^r)) by lia;now rewrite (proj2 (Val row (k-2^r) I ltac:(lia))).
  - split;[apply Forall_app;split;auto using Forall_cons,Forall_nil|].
    pose proof (append_charge (scans cap r) [c]) as [X Y];rewrite X,Y;
    cbn [effort time c round width lane_program budget expression_bound code plusE ltE minusE];nia.
Qed.
Definition run_all n cap:=PRAMPacking.program n cap++scans cap (scan_depth cap).
Theorem segmented_prefix n cap m:let s:=m 0 in prefix s n<=cap->
 let cs:=run_all n cap in let final:=run cs m in
 Forall legal_stage (history cs m) /\effort cs<=(n+cap+1)*(90*(scan_depth n+2)+16*scan_depth cap) /\
 time cs<=90*(scan_depth n+2)+16*scan_depth cap /\
 forall row k,row<n->k<s row->let p:=prefix s row+k in
 final 3 p=prefix (fun j=>m 3 (prefix s row+j)) (S k).
Proof.
  intros s Size cs final;set (pack:=PRAMPacking.program n cap);set (packed:=run pack m).
  destruct (run_layout n cap m) as [L [W [D [Ports Loc]]]];fold s pack packed in Loc;fold pack in L,W,D.
  assert (Kept:forall i,packed 3 i=m 3 i).
  { unfold packed,pack,PRAMPacking.program;rewrite run_app;cbn [run];intros i;rewrite !untouched by discriminate.
    generalize (scan_depth n);intro r;induction r;[reflexivity|];cbn [scan_commands];rewrite run_app;cbn [run];rewrite untouched by discriminate;assumption. }
  destruct (interval_run cap s n (fun row j=>m 3 (prefix s row+j)) packed
    ltac:(intros row k I K;destruct (Loc _ _ I K Size) as [_ [_ B]];auto) Size (scan_depth cap)) as [V [Leg [B T]]].
  unfold final,cs,run_all;rewrite history_app,run_app;fold pack packed;split;[now apply Forall_app|].
  pose proof (append_charge pack (scans cap (scan_depth cap))) as [X Y];rewrite X,Y;split;[nia|];split;[lia|].
  intros row k I K;rewrite (proj2 (V row k I K));apply scan_inclusive;
    pose proof (prefix_mono s (S row) n ltac:(lia));cbn [prefix] in H;lia.
Qed.
