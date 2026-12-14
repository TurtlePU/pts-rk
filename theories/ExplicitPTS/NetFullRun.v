From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetAdd NetALU NetFraming NetControl NetCircuit NetInput NetPrecision NetFiniteRun NetRawRun NetScheduleBound NetStore NetStage NetProgram NetFrameWidth NetWidthAnalysis NetFormWidth NetAdditive NetMeasuredRun NetKernelBudget NetPipelineBudget NetCompactChecker NetTreeChecker PRAMScan.
From PTSrk.ExplicitPTS Require PRAMCompactMachine PRAMTreeMachine PRAMProgram PRAMState.
Import ListNotations.
Definition verdict (mode:bool) ws:=if mode then tree_verdict ws else compact_verdict ws.
Lemma raw_result mode ws bits:Forall(fun xs:list bool=>length xs<=bits)ws->let cs:=raw mode(length ws)bits in let z:=PRAMState.run cs(input_store ws)334 0 in
 Forall PRAMProgram.legal_stage(PRAMState.history cs(input_store ws)) /\(z=0 \/z=1) /\(z=1<->verdict mode(map number ws)).
Proof. intro F;assert(Fit:Forall(fun x=>x<2^bits)(map number ws)).
 { apply Forall_map;apply Forall_forall;intros x I;pose proof(proj1(Forall_forall _ _)F x I)as L;change(length x<=bits)in L;
   eapply Nat.lt_le_trans;[apply word_range|apply Nat.pow_le_mono_r;lia]. }
 destruct mode;cbn [raw verdict];[pose proof(PRAMTreeMachine.from_words(map number ws)bits(input_store ws)Fit(raw_words ws))as E|
 pose proof(PRAMCompactMachine.from_words(map number ws)bits(input_store ws)Fit(raw_words ws))as E];
 rewrite length_map in E;destruct E as [L [D [Acc _]]];exact(conj L(conj D Acc)). Qed.
Definition bank_height h cs:=Nat.log2_up(max_width cs)-h+h.
Definition checker (mode:bool) count bits h:=let cs:=raw mode count bits in application(used_ports 334 cs)h(Nat.log2_up(max_width cs)-h)0 cs 334.
Definition width_budget mode n bits H:=H+bits+peak(overall mode n bits H bits)+1.
Theorem checked_pipeline mode ws bits h t:regular h t->words t=map stream ws++repeat Blank (2^h-length ws)->Forall(fun x:list bool=>length x<=bits)ws->
 let cs:=raw mode(length ws)bits in let n:=length ws/4 in let H:=bank_height h cs in let p:=used_ports 334 cs in let w:=width_budget mode n bits H in
 exists bs d v,NetCircuit.runs(Begin(checker mode(length ws)bits h)t)d v(stream bs) /\(number bs=0 \/number bs=1) /\
 (number bs=1<->verdict mode(map number ws)) /\d<=rounds_bound p H w cs /\v<=rounds_bound p H w cs*2^H.
Proof. intros R E F cs n H p w;set(m:=input_store ws);set(b:=fun _:nat=>bits);set(extra:=Nat.log2_up(max_width cs)-h).
 pose proof(measured_pipeline mode(length ws)bits H bits b ltac:(intro j;apply Nat.le_refl))as [_ [_ [Peak _]]];fold cs n in Peak.
 assert(W:word_limit H b cs<=w /\H<w /\bits<=w)by(unfold w,width_budget;lia).
 pose proof(binary_capacity(max_width cs))as Size;assert(Max:max_width cs<=2^H)by(eapply Nat.le_trans;[exact Size|apply Nat.pow_le_mono_r;unfold H,bank_height;lia]);
 destruct(capacity 334 cs H Max)as [Ports Ans];fold p in Ports,Ans.
 assert(Ws:Forall(fun c=>PRAMState.width c<=2^H)cs)by(eapply Forall_impl;[|exact Ports];intros a [_ A];exact A).
 assert(Ps:Forall(fun c=>(forall side,src c side<p)/\PRAMState.destination c<p)cs)by(eapply Forall_impl;[|exact Ports];intros a [A _];exact A).
 destruct(raw_result mode ws bits F)as [L [D Ok]];fold cs m in L,D,Ok.
 assert(M:ports_sound b m)by(exact(input_small ws bits F)).
 pose proof(measured_history H cs b m M Ws w ltac:(lia) p Ps L)as Good.
 assert(Bits:Forall(fun x:list bool=>length x<=w)ws)by(eapply Forall_impl;[|exact F];intros x J;change(length x<=bits)in J;change(length x<=w);lia).
 destruct(balanced_schedule p h extra w cs 334 ws t ltac:(change(H<w);lia) Ans R E Bits Good)as [out [Run [Bw Value]]];
 destruct(computation_cost p h extra w cs 334 m _ _ Ans Good Run)as [d [v [Go [Rd Work]]]].
 exists out,d,v;split;[unfold checker,application;fold cs p extra;rewrite(schedule_irrelevant p w cs);exact Go|rewrite Value;fold m;tauto]. Qed.
