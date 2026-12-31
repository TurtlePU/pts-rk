From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import PRAMScan PRAMProgram PRAMState PRAMRows.
Import ListNotations.

(** Canonical allocations and subviews for the two source ports of a lane
    program. These instructions also account for gathering strided record
    fields and for copying two previously produced ranges into one bank. *)
Definition region (m:store) p offset count (f:bank):=forall i,i<count->m p (offset+i)=f i.
Definition direct m p count f:=region m p 0 count f.
Definition read_word s base stride:=ReadAt s (plusE (Const base) (Calc Times Lane (Const stride))).
Definition column n src dst base stride:=Command n src src dst (Publish Lane (read_word LeftBank base stride)).
Definition concatenate a b src1 offset1 src2 offset2 dst:=Command (a+b) src1 src2 dst
  (Publish Lane (Select (ltE Lane (Const a)) (read_word LeftBank offset1 1)
    (ReadAt RightBank (plusE (Const offset2) (minusE Lane (Const a)))))).
Lemma column_effect n src dst base stride m:
  let c:=column n src dst base stride in legal_stage (as_stage c m) /\
  direct (transition c m) dst n (fun i=>m src (base+i*stride)) /\
  stage_work (as_stage c m)<=10*n /\ stage_span (as_stage c m)<=10.
Proof.
  intro c;destruct (command_lane c m ltac:(intros;reflexivity)) as [J V];split;auto;split.
  - intros i I;apply (V _ I).
  - pose proof (stage_work_bound (as_stage c m));pose proof (stage_span_bound (as_stage c m));
    cbn [as_stage c column width lanes lane_program local budget expression_bound plusE read_word Nat.add] in *;lia.
Qed.
Theorem concatenate_effect a b p off q off' dst m :
  let c:=concatenate a b p off q off' dst in legal_stage (as_stage c m) /\
  region (transition c m) dst 0 a (fun i=>m p (off+i)) /\
  region (transition c m) dst a b (fun i=>m q (off'+i)) /\
  stage_work (as_stage c m)<=20*(a+b) /\ stage_span (as_stage c m)<=20.
Proof.
  intro c;destruct (command_lane c m ltac:(intros;reflexivity)) as [J V];split;auto;split.
  - intros i I;change (transition c m (destination c) i=m p (off+i));rewrite (V i ltac:(change (i<a+b);lia)).
    cbn [c concatenate incoming banks left_port right_port lane_program execute eval calculate ltE read_word minusE plusE snd];
    rewrite (proj2 (Nat.ltb_lt _ _) I);cbn [Nat.eqb Nat.b2n];now rewrite Nat.mul_1_r.
  - split.
    + intros i I;change (transition c m (destination c) (a+i)=m q (off'+i));rewrite (V (a+i) ltac:(change (a+i<a+b);lia)).
      cbn [c concatenate incoming banks left_port right_port lane_program execute eval calculate ltE read_word minusE plusE snd];
      rewrite (proj2 (Nat.ltb_ge (a+i) a) ltac:(lia));cbn [Nat.eqb Nat.b2n];f_equal;lia.
    + pose proof (stage_work_bound (as_stage c m));pose proof (stage_span_bound (as_stage c m));
      cbn [as_stage c concatenate width lanes lane_program local budget expression_bound eqE ltE minusE plusE read_word Nat.max Nat.add] in *;lia.
Qed.
