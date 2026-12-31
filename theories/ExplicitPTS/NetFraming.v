From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetExchange NetAdd NetControl NetCircuit NetCost NetEnv NetStage NetStore NetInput NetScheduleBound NetFrameWidth.
From PTSrk.ExplicitPTS Require Import Framing RAMFrameLanes FrameDriver RecordCodec PRAMProgram PRAMState.
Import ListNotations.
Definition frame_answer k ws:=Nat.b2n (aligned(map number ws)&&framed k(records(map number ws))).
Lemma correct_run ws k :PRAMState.run(driver(length ws) k)(input_store ws) 5 0=frame_answer k ws.
Proof. pose proof (frame_from_words(map number ws)(input_store ws)k ltac:(intro i;unfold input_store,array;change(number(nth i ws [])=nth i(map number ws)(number []));now rewrite map_nth)) as [E _];
  rewrite length_map in E;exact E. Qed.
Lemma binary_capacity n :n<=2^Nat.log2_up n.
Proof. destruct n;[cbn;lia|apply Nat.log2_up_le_pow2;lia]. Qed.
Lemma frames_fit h i :h<frame_bits h i.
Proof. unfold frame_bits;lia. Qed.
Definition controller h inw k n:=application 6 h 0 (frame_bits h inw)(driver n k)5.
Theorem balanced_frame h inw k ws t :regular h t->words t=map stream ws++repeat Blank (2^h-length ws)->
  Forall(fun xs:list bool=>length xs<=inw) ws ->exists bs d v,
    NetCircuit.runs(Begin(controller h inw k (length ws))t)d v(stream bs) /\number bs=frame_answer k ws /\
    d<=rounds_bound 6 h (frame_bits h inw)(driver(length ws)k) /\v<=rounds_bound 6 h(frame_bits h inw)(driver(length ws)k)*2^h.
Proof. intros R E W;assert(N:length ws<=2^h) by (pose proof(regular_length _ _ R)as L;rewrite E,length_app,length_map in L;lia).
  set(w:=frame_bits h inw);set(cs:=driver(length ws)k);pose proof(frame_schedule_width h inw ws k N W)as Good;fold w cs in Good.
  assert (W':Forall(fun xs:list bool=>length xs<=w)ws).
  { assert(0<base_factor^4) by (apply Nat.neq_0_lt_0,Nat.pow_nonzero;unfold base_factor;lia).
    eapply Forall_impl;[|exact W];intros a X;change(length a<=inw) in X;change(length a<=w);unfold w,frame_bits,pre_bits,word_base;nia. }
  destruct(balanced_schedule 6 h 0 w cs 5 ws t (frames_fit _ _) ltac:(lia) R E W' Good)as [bs [T [Bw Ans]]].
  destruct(computation_cost 6 h 0 w cs 5 (input_store ws) _ _ ltac:(lia) Good T)as [d [v [Run [D V]]]].
  exists bs,d,v;split;[exact Run|split;[rewrite Ans;apply correct_run|auto]]. Qed.
Theorem framed_serial_bits c k ws :0<c->Forall(fun xs:list bool=>length xs=NetBits.width c(length ws)) ws ->
  let h:=Nat.log2_up(length ws) in let i:=NetBits.width c(length ws) in let cs:=driver(length ws)k in
  exists t bs b d v,NetBits.run c b (boundary_state c 0 (concat ws)[])(Pack(Answer t)) /\
    NetCircuit.runs(Begin(controller h i k(length ws))t)d v(stream bs) /\number bs=frame_answer k ws /\
    b<=(100+c)*(length(concat ws)+1) /\d<=rounds_bound 6 h (frame_bits h i)cs /\v<=rounds_bound 6 h(frame_bits h i)cs*2^h.
Proof. intros C W h i cs;destruct(serial_bit_bank c ws C W)as [b [t [T [R [E B]]]]].
  destruct(balanced_frame h i k ws t R E ltac:(eapply Forall_impl;[|exact W];intros a A;cbn in A|-*;unfold i;lia))as [bs [d [v [Run [Ans [D V]]]]]].
  exists t,bs,b,d,v;intuition assumption. Qed.
