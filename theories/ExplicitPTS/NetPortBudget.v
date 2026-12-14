From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetAdd NetInput NetFiniteRun NetRawRun NetFullRun NetRateAlgebra NetFullRate NetChosenLayout NetAllocatedRun NetBootFields NetVerificationFunds NetVerifier NetPortVerifier NetHostTemplates NetPortHostRun NetPortTravel NetPortEngines NetPortCompile NetPortCounter PRAMScan PRAMSourceTape PRAMState PRAMStencil PRAMStencilScript PRAMGeneratorMachine PRAMExecutableCost PRAMCompileAndTag PRAMSerialBudget PRAMPortSerial RAMIntegratedVerifier RAMStencilGrade RAMSourceFunding RAMPortGraph.
Import ListNotations.
Definition generates p q c b flags t:=exists B,polynomial B /\forall K fields,length fields<=length flags->RAMStencilGrade.fields flags K fields->
 forall o:term NetPortVerifier.symbol Datatypes.unit,exists d v,NetPortTravel.walk NetPortVerifier.positive(NetPortVerifier.table p q c)
 (script_call p q b(PRAMPortSerial.input(environment fields []))o)d v(NetPortHostRun.returned p q(PRAMPortSerial.input(build t fields []))o) /\d<=B K /\v<=B K.
Definition overhead:=PRAMExecutableCost.coefficient+3.
Local Opaque PRAMExecutableCost.coefficient.
Lemma budget r d1 d2 chk u other tally p q comp:r<=tally->d1<=p->d2<=q->u<=PRAMExecutableCost.coefficient*(comp+2)->chk<=other->
 r+(d1+(1+(d2+(5+(u+(1+(chk+1)))))))<=(tally+(p+q+comp+10)+other)*overhead.
Proof. unfold overhead;intros;nia. Qed.
Lemma accounted mode c a:suitable a(allowance c)mode->
 let P:=RAMIntegratedVerifier.root a mode c Parameters in let Q:=RAMIntegratedVerifier.root a mode c Source in
 generates P Q c false [false](boot_params c)->generates P Q c true [false;false;true](source_job a mode)->
 exists p q f,polynomial p /\polynomial q /\polynomial f /\forall ws t,
 let n:=length ws in let h:=Nat.log2_up n in let i:=NetBits.width c n in let z:=Size n i h in
 regular h t->NetWords.words t=map NetBits.stream ws++List.repeat Blank(2^h-n)->Forall(fun x:list bool=>length x<=i)ws->
 PRAMSerialBudget.answer(reaches a mode c(bank t))(verdict mode(map number ws))(round_charge a mode p q f z*overhead)(work_charge a mode p q f z*overhead).
Proof. intros Fit P Q [p [PolyP Params]][q [PolyQ SourceRun]];destruct(physical_source_size mode)as [f [PolyF Tape]];
 exists p,q,f;split;[exact PolyP|split;[exact PolyQ|split;[exact PolyF|]]];intros ws t n h i z R E W;
 pose proof(admissible_input c n)as Z;change(admissible(allowance c)z)in Z;
 destruct(NetAllocatedRun.checked a(allowance c)mode ws i h t Fit Z R E W)as [out [d [v [Verify [Bit [Accept [D V]]]]]]];change(length ws)with n in Verify,D,V;fold z in Verify,D,V;
 set(raw:=PRAMPortSerial.input t);set(o:=@var NetPortVerifier.symbol Datatypes.unit tt);
 destruct(NetPortCounter.measured P Q c (fun _=>tt)h i ws t o R E W)as [r[w[Count [Live [R1 W1]]]]];change(r<=tally z)in R1;change(w<=tally z*2^h)in W1;
 destruct(fields_fit z)as [FP FQ];destruct(Params(grade_size z)[n] ltac:(reflexivity) FP(node(Host source)[raw;o]))as [dd [vv [P1 [D1 V1]]]];rewrite NetBootFields.prepare in P1;
 destruct(SourceRun(grade_size z)[n/4;n;i] ltac:(reflexivity) FQ(node(Host receive_source)[raw;o]))as [ds [vs [P2 [D2 V2]]]];rewrite(nodes a mode n i h)in P2;fold z in P2;
 set(cs:=NetFullRate.program mode z)in *;set(ps:=NetChosenLayout.ports a z)in *;set(g:=extra a mode z)in *;destruct(Fit z Z)as [Max _];fold cs ps in Max;
 destruct(NetFiniteRun.capacity 334 cs _ (covers(max_width cs)))as [Safe _];assert(Dest:Forall(fun x=>PRAMState.destination x<ps)cs)by(eapply Forall_impl;[|exact Safe];intros x [[_ Good] _];lia);
 destruct(NetPortCompile.compiled P Q c(fun _=>tt)ps g cs h 0 raw o Dest)as [u [Gen U]];
 pose proof(NetPortEngines.execute P Q c (fun _=>tt)_ _ _ _ _(node(Host finish)[o])Verify)as Final;
 pose proof(Tape(grade_size z)n i(count_grade z)ltac:(change(bits z<=grade_size z);unfold grade_size;lia))as Size;change(NetWords.agents(commands cs)<=f(grade_size z))in Size;
 pose proof(PRAMExecutableCost.assembly a mode f z cs Size)as B;fold ps g in B;assert(Build:u<=PRAMExecutableCost.coefficient*(compile_charge a mode f z+2))by lia;
 exists out,(r+(dd+(1+(ds+(5+(u+(1+(d+1)))))))),(w+(vv+(1+(vs+(5+(u+(1+(v+1))))))));split.
 - apply NetPortTravel.realize;[|lia];eapply NetPortTravel.link;[exact Count|eapply NetPortTravel.link;[exact P1|eapply NetPortTravel.link;[apply NetPortHostRun.prepared|eapply NetPortTravel.link;[exact P2|eapply NetPortTravel.link;[apply NetPortHostRun.parsed|eapply NetPortTravel.link;[exact Gen|eapply NetPortTravel.link;[apply NetPortHostRun.compiled|eapply NetPortTravel.link;[exact Final|apply NetPortHostRun.finished]]]]]]]].
 - split;[exact Bit|split;[exact Accept|split;[apply budget;assumption|unfold work_charge,controller;rewrite (Nat.mul_comm(2^height z)(tally z)),(Nat.mul_comm(2^total_height a mode z)(fee a mode z));change(height z)with h;apply budget;assumption]]]. Qed.
Theorem rate mode c a:suitable a(allowance c)mode->
 let P:=RAMIntegratedVerifier.root a mode c Parameters in let Q:=RAMIntegratedVerifier.root a mode c Source in
 generates P Q c false [false](boot_params c)->generates P Q c true [false;false;true](source_job a mode)->exists C d,PRAMPortSerial.balanced a mode c C d.
Proof. intros Fit P Q G H;destruct(accounted mode c a Fit G H)as [p [q [f [Pt [Qt [Ft Run]]]]]];
 destruct(charges(allowance c)a mode p q f Pt Qt Ft)as [Small0 Wide0];destruct(multiplying _ _ _ Small0 (NetRateAlgebra.fixed (allowance c)overhead))as [K [b Small]];destruct(wide_mul _ _ _ _ Wide0 (NetRateAlgebra.fixed (allowance c)overhead))as [J [e Wide]];
 exists(K+J),(b+e);intros ws t n h z R E W;destruct(Run ws t R E W)as [out [r [v [Go [Bit [Accept [D V]]]]]]];pose proof(admissible_input c n)as Z;specialize(Small z Z);specialize(Wide z Z);fold n h z in D,V;
 exists out,r,v;split;[exact Go|split;[exact Bit|split;[exact Accept|]]];pose proof(positive_scale z)as Pos;split.
 - eapply Nat.le_trans;[exact D|eapply Nat.le_trans;[exact Small|apply Nat.mul_le_mono;[lia|apply Nat.pow_le_mono_r;lia]]].
 - eapply Nat.le_trans;[exact V|eapply Nat.le_trans;[exact Wide|apply Nat.mul_le_mono_l,Nat.mul_le_mono;[lia|apply Nat.pow_le_mono_r;lia]]]. Qed.
