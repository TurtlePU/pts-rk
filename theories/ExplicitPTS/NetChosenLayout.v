From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetRateAlgebra NetFullRate NetFullRun PRAMScan PRAMTables PRAMControllerRate NetFrontRates NetFraming RAMEraseNet NetFiniteRun NetBounds NetStore NetScheduleBound NetKernelBudget NetInput NetPipelineBudget NetWidthAnalysis NetFleetPeak NetPrepShape PRAMProgram NetAdditive NetFormWidth NetFrameWidth.
Import ListNotations.
Record coefficients:=Coefficients{port_factor:nat;port_degree:nat;lane_factor:nat;lane_degree:nat}.
Definition ports a z:=335+port_factor a*scale z^port_degree a.
Definition capacity a mode z:=base mode z*(lane_factor a*scale z^lane_degree a)+1.
Definition prior z:=Nat.log2(NetRateAlgebra.words z).
Definition extra a mode z:=scan_depth(capacity a mode z)-prior z.
Definition total_height a mode z:=extra a mode z+height z.
Definition suitable a c mode:=forall z,admissible c z->used_ports 334(NetFullRate.program mode z)<=ports a z /\max_width(NetFullRate.program mode z)<=capacity a mode z.
Lemma sizes c mode:exists a,suitable a c mode.
Proof. destruct(allocated_ports c mode)as [P [u PP]];destruct(allocation c mode)as [L [v LL]];
 exists(Coefficients P u L v);intros z Z;specialize(PP z Z);specialize(LL z Z);unfold ports,capacity;cbn [port_factor port_degree lane_factor lane_degree];lia. Qed.
Lemma cap_wide a c mode:wide c mode(capacity a mode).
Proof. unfold capacity;apply wide_plus;[apply wide_mul;[apply wide_base|apply multiplying;[apply fixed|apply raised,unit]]|apply any_small,fixed]. Qed.
Lemma prior_fits z:NetRateAlgebra.words z<=2^height z->prior z<=height z.
Proof. intro Fit;unfold prior;destruct(NetRateAlgebra.words z)as [|k];[cbn;lia|].
 rewrite <-(Nat.log2_pow2(height z)ltac:(lia));now apply Nat.log2_le_mono. Qed.
Lemma height_prior c z:admissible c z->height z<=prior z+2.
Proof. intros [_ F].
 assert(X:2^height z<=2^(prior z+2)).
 { unfold prior;destruct(NetRateAlgebra.words z)as [|v]eqn:Count;[change (2^height z<=4);change(2^height z<=2)in F;lia|];pose proof(Nat.log2_spec(S v)ltac:(lia))as [_ I];rewrite Nat.pow_succ_r' in I;rewrite Nat.pow_add_r;change(2^2)with 4;lia. }
 apply(Nat.pow_le_mono_r_iff 2)in X;lia. Qed.
Lemma ample a mode z:NetRateAlgebra.words z<=2^height z->capacity a mode z<=2^total_height a mode z.
Proof. intros H;pose proof(prior_fits z H)as J;eapply Nat.le_trans;[apply covers|apply Nat.pow_le_mono_r;unfold total_height,extra;lia]. Qed.
Lemma padded_lanes a c mode:wide c mode(fun z=>2^total_height a mode z).
Proof. eapply wide_cut with(g:=fun z=>(capacity a mode z+1)*8+2^height z).
 - apply wide_plus;[apply wide_mul;[apply wide_plus;[apply cap_wide|apply any_small,fixed]|apply fixed]|apply input_wide].
 - intros z Z;cbn beta;pose proof(height_prior c z Z)as H;set(s:=scan_depth(capacity a mode z));unfold total_height,extra;fold s;
   destruct(Nat.le_decidable s(prior z))as [L|L];[replace(s-prior z+height z)with(height z)by lia;lia|].
   assert(2^(s-prior z+height z)<=2^(s+2))by(apply Nat.pow_le_mono_r;lia);rewrite(Nat.pow_add_r 2 s 2)in H0;change(2^2)with 4 in H0;pose proof(double_cap(capacity a mode z))as Doubling;change(2^s<=2*(capacity a mode z+1))in Doubling;lia. Qed.
Lemma physical_height a c mode:small c(total_height a mode).
Proof. apply(cut c _ (fun z=>Nat.log2_up(2^total_height a mode z)));[apply(log_wide c mode),padded_lanes|intros;cbn beta;now rewrite Nat.log2_up_pow2 by lia]. Qed.
Definition shape a mode z:=overall mode(records z)(bits z)(total_height a mode z)(bits z).
Definition limit a mode z:=width_budget mode(records z)(bits z)(total_height a mode z).
Definition fee a mode z:=rounds_bound(ports a z)(total_height a mode z)(limit a mode z)(NetFullRate.program mode z).
Lemma small_fee a c mode:small c(fee a mode).
Proof. assert(H:=physical_height a c mode);pose proof(syntax_small c mode)as S;
 assert(L:small c(fun z=>length(NetFullRate.program mode z)))by(eapply cut;[exact S|intros;cbn beta;apply commands_count]);
 assert(P:small c(ports a))by(unfold ports;apply adding;[apply fixed|apply multiplying;[apply fixed|apply raised,unit]]).
 assert(Peak:small c(fun z=>NetPipelineBudget.peak(shape a mode z))).
 { pose proof(compare_depth c mode)as D;pose proof(compare_literals c mode)as V;destruct mode;unfold shape;
 cbn [overall frontbound tree_bound mark_bound scope_bound compact_bound final_bound NetPipelineBudget.add NetPipelineBudget.peak];
 unfold PRAMTreeFrontWidth.peak,PRAMTreePrecision.moving_width,PRAMTreeScopeWidth.limit,PRAMVerifierWidth.result_width,PRAMVerifierWidth.request_width,total_width,main_width,PRAMTreeFrontWidth.frame_time,literal_width,initial_width,TreeDriver.rate;tame. }
 unfold fee,rounds_bound,code_bound,overhead,allocated,limit,width_budget;fold shape;tame. Qed.
