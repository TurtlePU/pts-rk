From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetAdd NetControl NetCircuit NetCost NetBounds NetStore NetFiniteRun NetMeasuredRun NetScheduleBound NetWidthAnalysis NetFormWidth NetAdditive NetFleetWidth NetControllerScale NetControllerLiterals NetKernelBudget NetFleetPeak NetFraming NetFrameRate NetFrontRates PRAMScan PRAMKernels PRAMControllerBounds PRAMControllerRun.
From PTSrk.ExplicitPTS Require PRAMController PRAMState.
Import ListNotations.
Lemma height_small cs M:max_width cs<=M+1->Nat.log2_up(max_width cs)<=scan_depth M+1.
Proof. intro N;destruct(max_width cs)as [|k];[cbn;lia|apply Nat.log2_up_le_pow2;[lia|]].
 pose proof(covers M);rewrite Nat.pow_add_r;cbn [Nat.pow];assert(0<2^scan_depth M)by(apply Nat.neq_0_lt_0,Nat.pow_nonzero;lia);lia. Qed.
Lemma literal_bits M:word_bits(immediate_limit M)<=scan_depth M+8.
Proof. apply NetAdditive.word_within;unfold immediate_limit;rewrite Nat.pow_add_r;change(2^8)with 256.
 pose proof(covers M);assert(0<2^scan_depth M)by(apply Nat.neq_0_lt_0,Nat.pow_nonzero;lia);lia. Qed.
Definition port_bound mode s:=341+(schedule_fee mode+tariff final_column)*s.
Definition nodes mode s:=(8*schedule_fee mode+128+8*tariff final_column)*s.
Definition pool mode s:=4*s+product final_column*(fixed_product mode*(4*s+8*(schedule_fee mode*s)*(3*s))+
 128*s+8*duration final_column*(3*s))+1.
Definition major mode x:=let s:=x+20 in let p:=port_bound mode s in let terms:=nodes mode s in let w:=pool mode s in
 (500*terms+30*(p+5)^2*(terms+1)+20*(s+1))*overhead s (allocated p s w).
Local Ltac monotone:=lazymatch goal with
 | |- ?x <= ?x =>apply Nat.le_refl
 | |- _+_<=_+_=>apply Nat.add_le_mono;monotone
 | |- _*_<=_*_=>apply Nat.mul_le_mono;monotone
 | |- _^?n <= _^?n =>apply Nat.pow_le_mono_l;monotone
 | _=>first [assumption|lia] end.
Lemma major_poly mode:exists C d,forall x,major mode x<=C*(1+x)^d.
Proof. assert(P:NetFrameRate.polynomial(fun z=>major mode(bw z))).
 { unfold major,port_bound,nodes,pool,overhead,allocated;
   let rec solvepoly:=lazymatch goal with
   | |- polynomial (fun z=>@?a z+@?b z)=>apply(poly_add a b);solvepoly
   | |- polynomial (fun z=>@?a z*@?b z)=>apply(poly_mul a b);solvepoly
   | |- polynomial (fun z=>@?a z^?b)=>apply(poly_power a b);solvepoly
   | |- polynomial (fun z=>bw z)=>apply(poly_cut _ scale poly_scale);unfold scale;lia
   | _=>apply poly_const end in solvepoly. }
 destruct P as [C [d E]];exists C,d;intro x;exact(E(Size 0 x 0)ltac:(unfold fits_input;cbn;lia)). Qed.
Definition run_width h I mode M:=let A:=initial_width h M in let B:=A+I in B+total_width mode M B A+1.
Lemma comparison_charge mode n q a cap fresh steps h I:let M:=width_limit mode n q a cap fresh steps in let cs:=PRAMController.execute mode n q a cap fresh steps in
 let p:=used_ports 333 cs in let w:=run_width h I mode M in h<=scan_depth M+1->
 code_bound p h cs*overhead h(allocated p h w)<=major mode (I+scan_depth M).
Proof. intros M cs p w H;set(s:=I+scan_depth M+20). assert(S:scan_depth M+2<=s /\h<=s /\I<=s)by(unfold s;lia).
 destruct(controller_dimensions mode n q a cap fresh steps)as [P _];fold M cs p in P;
 pose proof(source_program mode n q a cap fresh steps)as Q;fold M cs in Q.
 assert(Port:p<=port_bound mode s) by(unfold port_bound,port_limit in *;eapply Nat.le_trans;[exact P|monotone]).
 assert(Term:source_size cs<=nodes mode s) by(unfold nodes;eapply Nat.le_trans;[exact Q|monotone]).
 assert(Len:length cs<=nodes mode s)by(eapply Nat.le_trans;[apply commands_count|exact Term]).
 set(A:=initial_width h M);set(B:=A+I);assert(At:A<=3*s)by(unfold A,initial_width;pose proof(literal_bits M);unfold s;lia).
 assert(Bt:B<=4*s)by(unfold B;lia).
 assert(W:w<=pool mode s)by(unfold w,run_width,pool,total_width,main_width;fold A B;monotone).
 unfold major;fold s;unfold code_bound,overhead,allocated;monotone. Qed.
Theorem comparison_rate mode:exists C d,forall n q a cap fresh steps,let M:=width_limit mode n q a cap fresh steps in
 let cs:=PRAMController.execute mode n q a cap fresh steps in let h:=Nat.log2_up(max_width cs) in let p:=used_ports 333 cs in forall input:file h,
 let I:=file_width input p in let b:=fun _:nat=>I in let w:=run_width h I mode M in let m:=represented p input in
 let z:=semantics(PRAMController.schedule mode n q a cap fresh steps)m in exists bs r v,
 NetCircuit.runs(Begin(complete_code p w cs 333)(packed p input))r v(stream bs) /\(number bs=0 \/ number bs=1) /\
 (number bs=1<->(forall i,i<q->z 279 i<>0)/\(forall i,i<n->z 277 i<>0)) /\
 r<=C*(1+(I+scan_depth M))^d /\ v<=C*(M+1)*(1+(I+scan_depth M))^d.
Proof. destruct(major_poly mode)as [K [d Rate]];exists(4*K),d;intros n q a cap fresh steps M cs h p f I b w m z.
 set(A:=initial_width h M);set(B:=A+I);assert(H:h<A)by(unfold A,initial_width;lia).
 assert(A<=B)by(unfold B;lia);assert(Small:all_small B b)by(intro j;unfold b,B;lia).
 pose proof(comparison_width mode n q a cap fresh steps h b B H0 Small)as [Peak Out];fold cs M A in Peak.
 assert(Hw:h<w /\I<=w /\word_limit h b cs<=w)by(unfold w,run_width;fold A B;unfold B in *;lia).
 destruct(PRAMControllerRun.controller_answer mode n q a cap fresh steps m)as [L [D Ok]];fold cs z in L,D,Ok.
 assert(F:narrow p I f)by apply physically_bounded.
 assert(Mem:ports_sound b m)by(exact(own_bound h p f I F)).
 assert(N:max_width cs<=2^h)by(apply binary_capacity).
 destruct(capacity 333 cs h N)as [Size Dest];fold p in Size,Dest.
 assert(Widths:Forall(fun c=>PRAMState.width c<=2^h)cs)by(eapply Forall_impl;[|exact Size];intros x [_ W];exact W).
 assert(Ports:Forall(fun c=>(forall side,src c side<p)/\PRAMState.destination c<p)cs)by(eapply Forall_impl;[|exact Size];intros x [W _];exact W).
 pose proof(measured_history h cs b m Mem Widths w ltac:(lia) p Ports L)as Valid.
 assert(Ready:narrow p w f)by(intros i J;destruct(F i J)as [U V];split;[intros j T;specialize(U j T);lia|lia]).
 destruct(measured_file p h w cs 333 f m Dest ltac:(lia) Ready (own_file _ _ _) Valid)as [bs [r [v [Go [Val [R V]]]]]].
 exists bs,r,v;split;[exact Go|rewrite Val;split;[exact D|split;[exact Ok|]]].
 destruct(controller_dimensions mode n q a cap fresh steps)as [_ Maximum];fold M cs in Maximum;
 pose proof(height_small cs M Maximum)as Height;fold h in Height.
 pose proof(comparison_charge mode n q a cap fresh steps h I Height)as Fee;fold M cs p w in Fee;
 set(x:=I+scan_depth M);fold x;fold x in Fee;pose proof(Rate x)as Bound.
 pose proof(padded_capacity(max_width cs))as Lanes;fold h in Lanes.
 assert(V0:v<=K*(1+x)^d*(4*(M+1)))by(eapply Nat.le_trans;[exact V|apply Nat.mul_le_mono;lia]).
 split;nia. Qed.
