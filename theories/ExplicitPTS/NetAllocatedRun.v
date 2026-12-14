From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetAdd NetALU NetControl NetCircuit NetInput NetPrecision NetFiniteRun NetRawRun NetScheduleBound NetStore NetStage NetProgram NetFrameWidth NetWidthAnalysis NetFormWidth NetAdditive NetMeasuredRun NetKernelBudget NetPipelineBudget NetCompactChecker NetFullRun NetRateAlgebra NetFullRate NetChosenLayout PRAMScan.
From PTSrk.ExplicitPTS Require PRAMProgram PRAMState.
Import ListNotations.
Definition application a mode z:=NetInput.application (ports a z)(height z)(extra a mode z)0 (NetFullRate.program mode z)334.
Lemma regular_count h t ws:regular h t->NetWords.words t=map NetBits.stream ws++repeat Blank (2^h-length ws)->length ws<=2^h.
Proof. intros R E;pose proof(NetWords.regular_length _ _ R)as H;rewrite E,length_app,length_map,repeat_length in H;lia. Qed.
Theorem checked a c mode ws bits h t:let z:=Size(length ws)bits h in suitable a c mode->admissible c z->regular h t->
 NetWords.words t=map NetBits.stream ws++repeat Blank (2^h-length ws)->Forall(fun x:list bool=>length x<=bits)ws->
 exists out d v,NetCircuit.runs(Begin(application a mode z)t)d v(NetBits.stream out) /\(number out=0 \/number out=1) /\
 (number out=1<->verdict mode(map number ws)) /\d<=fee a mode z /\v<=fee a mode z*2^total_height a mode z.
Proof. intros z Fits Z R E F;set(H:=total_height a mode z);set(p:=ports a z);set(w:=NetChosenLayout.limit a mode z);set(cs:=NetFullRate.program mode z);set(b:=fun _:nat=>bits);set(m:=input_store ws).
 destruct(Fits z Z)as [Ports Size];fold cs p in Ports,Size;assert(N:length ws<=2^h)by(eapply regular_count;eassumption).
 pose proof(ample a mode z N)as Cap;fold H in Cap;assert(Max:max_width cs<=2^H)by lia;destruct(NetFiniteRun.capacity 334 cs H Max)as [Bound Ans].
 assert(Ws:Forall(fun c=>PRAMState.width c<=2^H)cs)by(eapply Forall_impl;[|exact Bound];intros x [_ I];exact I).
 assert(Ps:Forall(fun c=>(forall side,src c side<p)/\PRAMState.destination c<p)cs)by(eapply Forall_impl;[|exact Bound];intros x [[J K] I];split;[intro s;specialize(J s);lia|lia]).
 assert(P:334<p)by lia.
 pose proof(measured_pipeline mode(length ws)bits H bits b ltac:(intro j;apply Nat.le_refl))as [_ [_ [Peak _]]];change(word_limit H b cs<=peak(overall mode(length ws/4)bits H bits))in Peak;
 assert(W:word_limit H b cs<=w /\H<w /\bits<=w)by(unfold w,NetChosenLayout.limit,width_budget;fold H;change(records z)with(length ws/4);change(NetRateAlgebra.bits z)with bits;lia).
 destruct(raw_result mode ws bits F)as [Legal [Bit Ok]];change(Forall PRAMProgram.legal_stage(PRAMState.history cs m))in Legal;change(PRAMState.run cs m 334 0=0 \/PRAMState.run cs m 334 0=1)in Bit;
 pose proof(measured_history H cs b m (input_small ws bits F) Ws w ltac:(lia) p Ps Legal)as Good;
 assert(Bits:Forall(fun x:list bool=>length x<=w)ws)by(eapply Forall_impl;[|exact F];intros x Q;change(length x<=bits)in Q;change(length x<=w);lia).
 destruct(balanced_schedule p h (extra a mode z) w cs 334 ws t ltac:(change(H<w);lia) P R E Bits Good)as [out [Run [Bw Value]]];
 destruct(computation_cost p h (extra a mode z) w cs 334 m _ _ P Good Run)as [d [v [Go [Rd Work]]]];
 exists out,d,v;split;[unfold application,NetInput.application;fold cs p;rewrite(schedule_irrelevant p w cs);exact Go|rewrite Value;split;[exact Bit|split;[exact Ok|split;assumption]]]. Qed.
