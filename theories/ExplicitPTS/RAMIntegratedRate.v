From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetAdd NetCircuit NetInput NetFrameWidth NetFiniteRun NetRawRun NetPipelineBudget NetFullRun NetRateAlgebra NetFullRate NetChosenLayout NetAllocatedRun NetFullSourceGrade NetBootFields NetSourceApplication NetVerificationFunds NetVerifier PRAMScan PRAMSourceTape PRAMStencil PRAMStencilScript PRAMScriptCost PRAMUniformStencil RAMScalarKernel RAMStencilGrade RAMSourceFunding.
Import ListNotations.
From PTSrk.ExplicitPTS Require Import NetSupervisor NetDispatchCompiled NetPhysicalCircuit PRAMWireControl RAMGeneratorNet RAMIntegratedVerifier RAMIntegratedStages RAMIntegratedCount.
Definition overhead:=NetDispatchCompiled.cost+3.
Local Opaque NetDispatchCompiled.cost.
Lemma budget account chk p q compile u other:
 u<=NetDispatchCompiled.cost*(compile+2)->chk<=other->
 account+(S p+(1+(S q+(4+(S u+(S chk+1)))))) <= (account+(p+q+compile+10)+other)*overhead.
Proof. unfold overhead;intros;nia. Qed.
Lemma funded_program mode c a:suitable a(allowance c)mode->
 exists p q f,polynomial p /\polynomial q /\polynomial f /\forall ws t,
 let n:=length ws in let h:=Nat.log2_up n in let i:=NetBits.width c n in let z:=Size n i h in
 regular h t->NetWords.words t=map NetBits.stream ws++List.repeat Blank(2^h-n)->Forall(fun x:list bool=>length x<=i)ws->
 exists out,bounded a mode c(outer(Balanced t))(outer(Halt(NetBits.stream out)))(round_charge a mode p q f z*overhead)(work_charge a mode p q f z*overhead) /\
 (number out=0 \/ number out=1) /\(number out=1<->verdict mode(map number ws)).
Proof. intro Fit;destruct(pre_valid c)as [L [C G]],(job_valid a mode)as [J [K M]];
 destruct(RAMGeneratorNet.generated _ _ L C G)as [p [PolyP Params]],(RAMGeneratorNet.generated _ _ J K M)as [q [PolyQ SourceRun]],(physical_source_size mode)as [f [PolyF Tape]];
 exists p,q,f;split;[exact PolyP|split;[exact PolyQ|split;[exact PolyF|]]];intros ws t n h i z R E W;
 pose proof(admissible_input c n)as Z;change(admissible(allowance c)z)in Z;
 destruct(NetAllocatedRun.checked a (allowance c)mode ws i h t Fit Z R E W)as [out [d [v [Verify [Bit [Accept [D V]]]]]]];change(length ws)with n in Verify,D,V;fold z in Verify,D,V;
 pose proof(RAMIntegratedCount.counted a mode c h i ws t R E W)as Count;fold n in Count;change(bounded a mode c(outer(Balanced t))(scripted Parameters t(call(root a mode c Parameters)(environment[n][]),[]))(tally z)(tally z*2^h))in Count;
 destruct(fields_fit z)as [FP FQ];pose proof(Params(grade_size z)[n] ltac:(reflexivity) FP)as [d1 [v1 [P1 [D1 V1]]]];rewrite NetBootFields.prepare in P1;
 pose proof(SourceRun(grade_size z)[n/4;n;i] ltac:(reflexivity) FQ)as [d2 [v2 [P2 [D2 V2]]]];rewrite (nodes a mode n i h) in P2;fold z in P2;
 pose proof(generated a mode c Parameters t [n] _ _ _ _ P1 D1 V1)as Phase1;pose proof(generated a mode c Source t [n/4;n;i] _ _ _ _ P2 D2 V2)as Phase2;
 set(cs:=NetFullRate.program mode z)in *;set(ps:=ports a z)in *;set(g:=extra a mode z)in *;
 destruct(Fit z Z)as [Max _];fold cs ps in Max;destruct(NetFiniteRun.capacity 334 cs _ (covers(max_width cs)))as [Safe _];
 assert(Dest:Forall(fun x=>PRAMState.destination x<ps)cs)by(eapply Forall_impl;[|exact Safe];intros x [[_ Good] _];lia);
 destruct(NetDispatchCompiled.application ps g cs h 0 Dest)as [u [Gen U]];
 pose proof(loaded a mode c t _ _ _ Gen)as PC;
 pose proof(RAMIntegratedStages.native a mode c Verdict _ _ _ _ Verify eq_refl)as Run;pose proof(Tape(grade_size z)n i(count_grade z)ltac:(change(bits z<=grade_size z);unfold grade_size;lia))as Size;change(agents(commands cs)<=f(grade_size z))in Size;
 assert(Build:u<=NetDispatchCompiled.cost*(compile_charge a mode f z+2)). { eapply Nat.le_trans;[exact U|apply Nat.mul_le_mono_l];unfold compile_charge;fold ps g;assert(((ps+3)^2+20)*agents(commands cs)<=((ps+3)^2+20)*f(grade_size z))by(now apply Nat.mul_le_mono_l);lia. }
 assert(Last:bounded a mode c(outer(Machine Verdict(Begin(NetAllocatedRun.application a mode z)t)))(outer(At Verdict(NetBits.stream out)))(S d)(S v))by(exists(S d),(S v);split;[exact Run|lia]);
 exists out;split;[|auto];eapply weaken;[eapply join;[exact Count|eapply join;[exact Phase1|eapply join;[apply single;eapply routing;reflexivity|eapply join;[exact Phase2|eapply join;[apply parsed|eapply join;[exact PC|eapply join;[exact Last|apply single; apply routing with(t:=NetSupervisor.outer(Halt(NetBits.stream out)));reflexivity]]]]]]]| |].
 - apply budget;assumption.
 - unfold work_charge,controller;rewrite (Nat.mul_comm(2^height z)(tally z)),(Nat.mul_comm(2^total_height a mode z)(fee a mode z));change(height z)with h;apply budget;assumption. Qed.
Theorem balanced_rate mode c:exists a C d,forall ws t,
 let n:=length ws in let h:=Nat.log2_up n in let i:=NetBits.width c n in let z:=Size n i h in
 regular h t->NetWords.words t=map NetBits.stream ws++List.repeat Blank(2^h-n)->Forall(fun x:list bool=>length x<=i)ws->
 exists out r v, RAMIntegratedVerifier.path a mode c(outer(Balanced t))r v(outer(Halt(NetBits.stream out))) /\(number out=0 \/ number out=1) /\
 (number out=1<->verdict mode(map number ws)) /\r<=C*scale z^d /\v<=base mode z*(C*scale z^d).
Proof. destruct(sizes(allowance c)mode)as [a Fit];destruct(funded_program mode c a Fit)as [p [q [f [P [Q [F Run]]]]]];
 destruct(charges(allowance c)a mode p q f P Q F)as [Small0 Wide0];
 destruct(multiplying _ _ _ Small0 (NetRateAlgebra.fixed (allowance c)overhead))as [K [b Small]];destruct(wide_mul _ _ _ _ Wide0 (NetRateAlgebra.fixed (allowance c)overhead))as [J [e Wide]];exists a,(K+J),(b+e);intros ws t n h i z R E W;
 destruct(Run ws t R E W)as [out [[r [v [Go [D V]]]][Bit Accept]]];pose proof(admissible_input c n)as Z;specialize(Small z Z);specialize(Wide z Z);fold n h i z in D,V;
 exists out,r,v;split;[exact Go|split;[exact Bit|split;[exact Accept|]]];pose proof(positive_scale z)as Pos;split.
 - eapply Nat.le_trans;[exact D|eapply Nat.le_trans;[exact Small|apply Nat.mul_le_mono;[lia|apply Nat.pow_le_mono_r;lia]]].
 - eapply Nat.le_trans;[exact V|eapply Nat.le_trans;[exact Wide|apply Nat.mul_le_mono_l,Nat.mul_le_mono;[lia|apply Nat.pow_le_mono_r;lia]]]. Qed.
