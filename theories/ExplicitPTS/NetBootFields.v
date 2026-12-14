From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetAdd NetVector NetRateAlgebra NetChosenLayout NetFullSource NetFullSourceGrade NetFullRate NetPipelineBudget NetFrameSource PRAMSourceTape PRAMStencil PRAMWireGrade RAMStencilGrade PRAMScan PRAMControllerRate.
Import ListNotations.
Fixpoint power_by (s:scalar)(k:nat):=match k with 0=>constant 1|S j=>times s(power_by s j)end.
Lemma powered s k f:read f(power_by s k)=read f s^k.
Proof. induction k;cbn [power_by read Nat.pow];congruence. Qed.
Lemma narrow_power s k flags:grade flags s=Some true->grade flags(power_by s k)=Some true.
Proof. intro H;induction k;cbn [power_by grade];[reflexivity|now rewrite H,IHk]. Qed.
Definition root_scale:=plus(depth(succ(input 0)))(constant 5).
Definition bank_count a:=plus(constant 335)(times(constant(port_factor a))(power_by root_scale(port_degree a))).
Definition lane_cap a (mode:bool):=let n:=input 0 in let factor:=if mode then constant 1 else succ(root n) in
 succ(times(times(succ n)factor)(times(constant(lane_factor a))(power_by root_scale(lane_degree a)))).
Definition growth a mode:=minus(depth(lane_cap a mode))(minus(depth(input 1))(constant 1)).
Definition boot_params c:=tuple[word(quarters(input 0));word(input 0);word(times(constant c)(depth(succ(input 0))))].
Definition source_job a mode:=tuple[unary(bank_count a);unary(growth a mode);NetFullSource.source mode].
Definition fields c count:=[count/4;count;NetBits.width c count].
Lemma width_spec c count:NetBits.width c count=c*scan_depth(S count).
Proof. unfold NetBits.width,exponent,scan_depth;rewrite Nat.log2_up_eqn by lia;f_equal;f_equal;f_equal;lia. Qed.
Lemma prepare c count v:build(boot_params c)[count]v=chain(map nat_word(fields c count)).
Proof. unfold boot_params,fields;rewrite build_tuple;cbn [map build read nth];rewrite quarters_at,width_spec;reflexivity. Qed.
Lemma nodes a mode count bits h v:let z:=Size count bits h in build(source_job a mode)[count/4;count;bits] v=
 chain[port_node(ports a z);port_node(extra a mode z);commands(NetFullRate.program mode z)].
Proof. intro z;unfold source_job;rewrite build_tuple;cbn [map build];rewrite full_source;
 unfold bank_count,growth,lane_cap,root_scale,ports,extra,capacity,prior,base,width_factor,scale,records;
 cbn [read nth z NetRateAlgebra.words NetRateAlgebra.bits];rewrite !powered;cbn [read nth];destruct mode;cbn [read];
 replace(scan_depth count-1)with(Nat.log2 count)by(unfold scan_depth;lia);replace(335+port_factor a*(scan_depth(count/4+1)+5)^port_degree a)with(335+port_factor a*(scan_depth(S(count/4))+5)^port_degree a)by(now rewrite Nat.add_1_r);
 now rewrite ?Nat.add_1_r,?Nat.add_1_l,?Nat.add_succ_r,?Nat.sub_0_r. Qed.
Lemma pre_valid c:linear(boot_params c)=true /\concrete(boot_params c)=true /\ graded [false](boot_params c)=true.
Proof. repeat split;reflexivity. Qed.
Lemma job_valid a mode:linear(source_job a mode)=true /\concrete(source_job a mode)=true /\graded input_flags(source_job a mode)=true.
Proof. unfold source_job,tuple;cbn [fold_right linear concrete graded];rewrite linear_source,concrete_source,graded_source;
 unfold bank_count,growth,lane_cap;cbn [grade];rewrite !narrow_power by reflexivity;destruct mode;repeat split;reflexivity. Qed.
