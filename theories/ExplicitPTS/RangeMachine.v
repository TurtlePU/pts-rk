From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import PRAMScan PRAMProgram PRAMState GroupedRanges.
Import ListNotations.

(** All queries read the same sorted bank. Each lane maintains the two
    endpoints in registers and writes its own lower bound. *)
Fixpoint search k:=match k with
  | 0=>Publish Lane (Var LowReg)
  | S k=>Branch (ltE (Var LowReg) (Var HighReg))
    (Assign MidReg (plusE (Var LowReg) (Half (minusE (Var HighReg) (Var LowReg))))
    (Assign PivotReg (ltE (ReadAt RightBank (Var MidReg)) (Var KeyReg))
    (Assign LowReg (Select (Var PivotReg) (plusE (Var MidReg) (Const 1)) (Var LowReg))
    (Assign HighReg (Select (Var PivotReg) (Var HighReg) (Var MidReg)) (search k)))))
    (Publish Lane (Var LowReg)) end.
Definition bounds queries n k key_port sorted dest:=Command queries key_port sorted dest
  (Assign KeyReg (ReadAt LeftBank Lane) (Assign LowReg (Const 0) (Assign HighReg (Const n) (search k)))).
Lemma search_value k m i r : execute m i r (search k)=
  (i,lower k (m RightBank) (r KeyReg) (r LowReg) (r HighReg)).
Proof.
  revert r;induction k;intros r;[reflexivity|].
  cbn [search lower execute ltE eval calculate];destruct (r LowReg <? r HighReg);[|reflexivity].
  cbn [Nat.b2n Nat.eqb execute ltE eval calculate setreg minusE plusE];rewrite IHk.
  unfold split_at;cbn [setreg];destruct (m RightBank _ <? r KeyReg);cbn;now rewrite ?Nat.add_1_r.
Qed.
Lemma lower_agrees k n f g x : (forall i,i<n->f i=g i) ->forall l r,l<=r<=n ->
  lower k f x l r=lower k g x l r.
Proof.
  intros E;induction k;intros l r B;cbn [lower];auto;destruct (Nat.ltb_spec0 l r);auto.
  unfold split_at;set (p:=l+(r-l)/2);assert (M:l<=p<r) by (unfold p;pose proof (Nat.div_mod (r-l) 2 ltac:(lia));lia).
  rewrite E by lia;destruct (g p <? x);apply IHk;lia.
Qed.
Lemma search_cost k : budget (search k)<=40*k+3.
Proof. induction k;cbn [search budget expression_bound plusE minusE ltE];lia. Qed.
Theorem parallel_bounds q h src sorted dest m grp :
  (forall j,j<2^h->m sorted j=keys h grp j) ->
  let c:=bounds q (2^h) (S h) src sorted dest in
  (forall i,i<q ->transition c m dest i=bound h grp (m src i)) /\ legal_stage (as_stage c m) /\
  stage_work (as_stage c m)<=50*q*(h+2) /\ stage_span (as_stage c m)<=50*(h+2).
Proof.
  intros E c;assert (V:forall i,execute (incoming m c) i initialized (lane_program c)=(i,bound h grp (m src i))).
  { intros i;unfold c,bounds;cbn [lane_program execute eval];rewrite search_value;cbn [setreg incoming left_port right_port banks].
    unfold bound;f_equal;apply lower_agrees with (n:=2^h);auto;lia. }
  destruct (command_lane c m ltac:(intros;rewrite V;reflexivity)) as [L D].
  split;[intros i I;change (transition c m (destination c) i=bound h grp (m src i));rewrite (D i I),V;reflexivity|];split;auto.
  pose proof (search_cost (S h));pose proof (uniform_blocks c m (50*(h+2)) ltac:(cbn [c bounds lane_program budget expression_bound];lia)) as [A B].
  change (width c) with q in A;split;nia.
Qed.
