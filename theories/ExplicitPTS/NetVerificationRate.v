From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetAdd NetCircuit NetInput NetFrameWidth NetFiniteRun NetRawRun NetPipelineBudget NetFullRun NetRateAlgebra NetFullRate NetChosenLayout NetAllocatedRun NetFullSourceGrade NetBootFields NetSourceApplication NetVerificationFunds NetVerifier PRAMScan PRAMSourceTape PRAMStencil PRAMStencilScript PRAMScriptCost PRAMUniformStencil RAMScalarKernel RAMStencilGrade RAMSourceFunding.
Import ListNotations.
Lemma scripted a mode c k raw q f out n: @executes RAMScalarKernel.machine (emit q)(environment f [])out n->
 bounded a mode c(generate k raw q(environment f []))(Generated k raw out)(S n)(S n).
Proof. intros [r [v [Go [R V]]]];exists(S r),(S v);split;[eapply NetVerifier.generated;[exact Go|reflexivity]|lia]. Qed.
Lemma funded_program mode c a:suitable a(allowance c)mode->
 exists p q f,polynomial p /\polynomial q /\polynomial f /\forall ws t,
 let n:=length ws in let h:=Nat.log2_up n in let i:=NetBits.width c n in let z:=Size n i h in
 regular h t->NetWords.words t=map NetBits.stream ws++List.repeat Blank(2^h-n)->Forall(fun x:list bool=>length x<=i)ws->
 exists out,bounded a mode c(Balanced t)(Halt(NetBits.stream out))(round_charge a mode p q f z)(work_charge a mode p q f z) /\
 (number out=0 \/ number out=1) /\(number out=1<->verdict mode(map number ws)).
Proof. intro Fit;destruct(pre_valid c)as [L [C G]],(job_valid a mode)as [J [K M]];
 destruct(PRAMUniformStencil.generated _ _ L C G)as [p [PolyP Params]],(PRAMUniformStencil.generated _ _ J K M)as [q [PolyQ SourceRun]],(physical_source_size mode)as [f [PolyF Tape]];
 exists p,q,f;split;[exact PolyP|split;[exact PolyQ|split;[exact PolyF|]]];intros ws t n h i z R E W;
 pose proof(admissible_input c n)as Z;change(admissible(allowance c)z)in Z;
 destruct(NetAllocatedRun.checked a (allowance c)mode ws i h t Fit Z R E W)as [out [d [v [Verify [Bit [Accept [D V]]]]]]];change(length ws)with n in Verify,D,V;fold z in Verify,D,V;
 pose proof(NetVerifier.counted a mode c h i ws t R E W)as Count;fold n in Count;change(bounded a mode c(Balanced t)(generate Parameters t(boot_params c)(environment[n][]))(tally z)(tally z*2^h))in Count;
 destruct(fields_fit z)as [FP FQ];pose proof(Params(grade_size z)[n] ltac:(reflexivity) FP)as P1;rewrite NetBootFields.prepare in P1;
 pose proof(SourceRun(grade_size z)[n/4;n;i] ltac:(reflexivity) FQ)as P2;rewrite (nodes a mode n i h) in P2;fold z in P2;
 pose proof(scripted a mode c Parameters t _ _ _ _ P1)as Phase1;pose proof(scripted a mode c Source t _ _ _ _ P2)as Phase2;
 set(cs:=NetFullRate.program mode z)in *;set(ps:=ports a z)in *;set(g:=extra a mode z)in *;
 destruct(Fit z Z)as [Max _];fold cs ps in Max;destruct(NetFiniteRun.capacity 334 cs _ (covers(max_width cs)))as [Safe _];
 assert(Dest:Forall(fun x=>PRAMState.destination x<ps)cs)by(eapply Forall_impl;[|exact Safe];intros x [[_ Good] _];lia);
 destruct(generated_application ps g cs h 0 Dest)as [u [Gen U]];destruct(compiled a mode c t _ _ _ Gen _ eq_refl)as [j [Jle Job]];
 pose proof(NetVerifier.native a mode c Verdict _ _ _ _ Verify)as Run;pose proof(Tape(grade_size z)n i(count_grade z)ltac:(change(bits z<=grade_size z);unfold grade_size;lia))as Size;change(agents(commands cs)<=f(grade_size z))in Size;
 assert(Build:j<=S(compile_charge a mode f z)). { unfold compile_charge;fold ps g;assert(((ps+3)^2+20)*agents(commands cs)<=((ps+3)^2+20)*f(grade_size z))by(now apply Nat.mul_le_mono_l);lia. }
 assert(PC:bounded a mode c(Compile t(Start(port_node ps)(port_node g)(commands cs)))(Machine Verdict(Begin(NetAllocatedRun.application a mode z)t)) j j)by(exists j,j;split;[exact Job|lia]);
 assert(Last:bounded a mode c(Machine Verdict(Begin(NetAllocatedRun.application a mode z)t))(At Verdict(NetBits.stream out))(S d)(S v))by(exists(S d),(S v);split;[exact Run|lia]);
 exists out;split;[|auto];eapply NetVerifier.weaken;[eapply NetVerifier.join;[exact Count|eapply NetVerifier.join;[exact Phase1|eapply NetVerifier.join;[apply NetVerifier.single;reflexivity|eapply NetVerifier.join;[exact Phase2|eapply NetVerifier.join;[apply NetVerifier.single;reflexivity|eapply NetVerifier.join;[exact PC|eapply NetVerifier.join;[exact Last|apply NetVerifier.single;reflexivity]]]]]]]| |].
 - unfold round_charge,controller;lia.
 - unfold work_charge,controller;rewrite (Nat.mul_comm(2^height z)(tally z)),(Nat.mul_comm(2^total_height a mode z)(fee a mode z));change(height z)with h;lia. Qed.
Theorem balanced_rate mode c:exists a C d,forall ws t,
 let n:=length ws in let h:=Nat.log2_up n in let i:=NetBits.width c n in let z:=Size n i h in
 regular h t->NetWords.words t=map NetBits.stream ws++List.repeat Blank(2^h-n)->Forall(fun x:list bool=>length x<=i)ws->
 exists out r v, NetVerifier.path a mode c(Balanced t)r v(Halt(NetBits.stream out)) /\(number out=0 \/ number out=1) /\
 (number out=1<->verdict mode(map number ws)) /\r<=C*scale z^d /\v<=base mode z*(C*scale z^d).
Proof. destruct(sizes(allowance c)mode)as [a Fit];destruct(funded_program mode c a Fit)as [p [q [f [P [Q [F Run]]]]]];
 destruct(charges(allowance c)a mode p q f P Q F)as [[K [b Small]][J [e Wide]]];exists a,(K+J),(b+e);intros ws t n h i z R E W;
 destruct(Run ws t R E W)as [out [[r [v [Go [D V]]]][Bit Accept]]];pose proof(admissible_input c n)as Z;specialize(Small z Z);specialize(Wide z Z);fold n h i z in D,V;
 exists out,r,v;split;[exact Go|split;[exact Bit|split;[exact Accept|]]];pose proof(positive_scale z)as Pos;split.
 - eapply Nat.le_trans;[exact D|eapply Nat.le_trans;[exact Small|apply Nat.mul_le_mono;[lia|apply Nat.pow_le_mono_r;lia]]].
 - eapply Nat.le_trans;[exact V|eapply Nat.le_trans;[exact Wide|apply Nat.mul_le_mono_l,Nat.mul_le_mono;[lia|apply Nat.pow_le_mono_r;lia]]]. Qed.
