From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetExchange NetAdd NetControl NetCircuit NetCost NetBounds NetStore NetInput NetPrecision NetFiniteRun NetFraming NetFrameWidth NetScheduleBound.
From PTSrk.ExplicitPTS Require PRAMProgram PRAMState.
Import ListNotations.
Definition input_precision ws:=fold_right Nat.max 0(map (@length bool)ws).
Lemma input_lengths ws:Forall(fun x:list bool=>length x<=input_precision ws)ws.
Proof. apply Forall_forall;intros x I;apply member_bound,I. Qed.
(** Raw word input at port zero, including the construction and growth
    of all physical named banks. The only program premise is legal
    exclusive writes on the actual run. *)
Theorem raw_schedule answer cs h t ws:
 let extra:=Nat.log2_up(max_width cs)-h in let H:=extra+h in let ports:=used_ports answer cs in
 let b:=H+input_precision ws+1 in let w:=precision b cs in regular h t->
 words t=map stream ws++repeat Blank (2^h-length ws)->
 Forall PRAMProgram.legal_stage(PRAMState.history cs(input_store ws))->
 exists bs d v,NetCircuit.runs(Begin(application ports h extra w cs answer)t)d v(stream bs) /\number bs=PRAMState.run cs(input_store ws)answer 0 /\
 d<=rounds_bound ports H w cs /\v<=rounds_bound ports H w cs*2^H.
Proof. intros extra H ports b w R E L;pose proof(binary_capacity(max_width cs))as Size.
 assert(Max:max_width cs<=2^H)by(eapply Nat.le_trans;[exact Size|apply Nat.pow_le_mono_r;unfold H,extra;lia]).
 destruct(capacity answer cs H Max)as [Ports A];fold ports in Ports,A.
 assert(B:H<b /\input_precision ws<=b) by(unfold b;lia);destruct B as [HB WB].
 assert(W:Forall(fun x:list bool=>length x<=b)ws) by(eapply Forall_impl;[|apply input_lengths];intros x I;change(length x<=input_precision ws)in I;change(length x<=b);lia).
 pose proof(numerical_run H ports cs Ports b (input_store ws)HB (input_small _ _ W)L)as Good;fold w in Good.
 pose proof(complete_width b cs)as Wb;fold w in Wb.
 assert(Bits:Forall(fun x:list bool=>length x<=w)ws)by(eapply Forall_impl;[|exact W];intros x I;change(length x<=b)in I;change(length x<=w);lia).
 destruct(balanced_schedule ports h extra w cs answer ws t ltac:(fold H;lia) A R E Bits Good)as [bs [Run [Bw N]]].
 destruct(computation_cost ports h extra w cs answer (input_store ws)_ _ A Good Run)as [d [v [Go [D V]]]];exists bs,d,v;intuition assumption. Qed.
