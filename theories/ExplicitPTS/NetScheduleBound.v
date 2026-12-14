From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetControl NetCircuit NetCost NetEnv NetVector NetProgram NetStage NetBounds NetStore NetInput.
From PTSrk.ExplicitPTS Require PRAMState.
Import ListNotations.

Lemma pack_cost_bound (fs:list code) m : Forall(fun p=>instructions p<=m)fs ->
  instructions(pack_fields fs)<=1+(3+m)*length fs.
Proof. induction 1;cbn [length pack_fields fan instructions];[lia|rewrite Nat.mul_succ_r;lia]. Qed.
Lemma load_cost c ports : (forall s,src c s<ports)->instructions(load c)<=1+4*(8+2*ports).
Proof. intro I;specialize(I PRAMProgram.LeftBank) as L;specialize(I PRAMProgram.RightBank) as R;cbn [src] in L,R;unfold load,port_data,port_default;
  cbn [pack_fields fan instructions];rewrite !projection_cost;lia. Qed.
Lemma store_cost n dst :instructions(store_code n dst)<=1+(10+2*n)*n.
Proof. unfold store_code;set(fs:=map (fun i=>new_field i dst)(seq 0 n)).
  assert (F:Forall (fun p=>instructions p<=7+2*n)fs).
  { apply Forall_forall;intros x I;unfold fs in I;apply in_map_iff in I as [i [<- I]];apply in_seq in I.
    unfold new_field;destruct (_=?_);cbn [fan instructions];rewrite ?projection_cost;lia. }
  pose proof(pack_cost_bound _ _ F) as A;unfold fs in A |- *;rewrite length_map,length_seq in A;nia.
Qed.
Lemma command_cost n w c : (forall s,src c s<n)->instructions(command_code n w c)<=
  500*(program_size(PRAMState.lane_program c)+10)+25*(n+5)^2.
Proof. intros I;unfold command_code;cbn [instructions fan];pose proof(load_cost _ _ I);pose proof(store_cost n (PRAMState.destination c));
  pose proof(stage_code_bound w (PRAMState.width c)(PRAMState.lane_program c));cbn [Nat.pow];nia. Qed.
Fixpoint source_size (cs:list PRAMState.command):=match cs with []=>0|c::tl=>program_size(PRAMState.lane_program c)+10+source_size tl end.
Lemma schedule_cost n h w cs :forall m,valid_schedule n h w m cs->
  instructions(schedule n w cs)<=1+500*source_size cs+26*(n+5)^2*length cs.
Proof. induction cs as [|c tl IH];intros m V;cbn [schedule instructions source_size length];[lia|].
  destruct V as [[I _] Good]. specialize(IH _ Good). pose proof(command_cost n w c I) as E.
  change (1+instructions(command_code n w c)+instructions(schedule n w tl)<=1+500*(program_size(PRAMState.lane_program c)+10+source_size tl)+26*(n+5)^2*S(length tl)).
  rewrite Nat.mul_succ_r. assert (0<(n+5)^2) by (pose proof (Nat.pow_nonzero (n+5) 2 ltac:(lia));lia). lia. Qed.
Lemma grow_cost d : instructions(grow d)<=1+10*d.
Proof. induction d;cbn [grow double_code fan instructions];lia. Qed.
Lemma input_file_cost n : instructions(input_file n)<=1+10*n.
Proof. unfold input_file;set(fs:=map load_port (seq 0 n));assert (F:Forall (fun p=>instructions p<=7) fs).
  { apply Forall_forall;intros x I;unfold fs in I;apply in_map_iff in I as [i [<- _]];unfold load_port;destruct (_=?_);cbn [fan instructions];lia. }
  pose proof(pack_cost_bound _ _ F) as L;unfold fs in L |- *;rewrite length_map,length_seq in L;lia.
Qed.
Lemma head_cost h :instructions(first_lane h)<=1+4*h.
Proof. induction h;cbn [first_lane instructions];lia. Qed.
Definition code_bound ports H cs :=500*source_size cs+30*(ports+5)^2*(length cs+1)+20*(H+1).
Theorem application_cost ports h extra w cs answer m : answer<ports ->valid_schedule ports (extra+h) w m cs->
  instructions(application ports h extra w cs answer)<=code_bound ports (extra+h) cs.
Proof. intros A V;unfold application,accept_words,port_data,code_bound;cbn [instructions];rewrite projection_cost.
  pose proof(grow_cost extra);pose proof(input_file_cost ports);pose proof(head_cost (extra+h));pose proof(schedule_cost _ _ _ _ _ V);cbn [Nat.pow] in *;nia. Qed.
Definition rounds_bound ports h w cs:=code_bound ports h cs*overhead h (allocated ports h w).
Corollary computation_cost ports h extra w cs answer m x y :let H:=extra+h in answer<ports->valid_schedule ports H w m cs->
  executes H (allocated ports H w)(application ports h extra w cs answer)x y->
  exists d v,NetCircuit.runs(Begin(application ports h extra w cs answer)x)d v y /\
    d<=rounds_bound ports H w cs /\v<=rounds_bound ports H w cs*2^H.
Proof. intros H A V [d [v [T [D C]]]];exists d,v;split;[exact T|].
  pose proof(application_cost _ _ _ _ _ _ _ A V) as S;destruct(unit_budget H (allocated ports H w)) as [Z B];unfold rounds_bound.
  rewrite <-Nat.mul_assoc;split;eapply Nat.le_trans;[exact D|apply Nat.mul_le_mono;assumption|exact C|apply Nat.mul_le_mono;assumption]. Qed.
