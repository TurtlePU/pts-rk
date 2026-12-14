From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetRateAlgebra NetChosenLayout NetFullRate NetFrontRates PRAMScan NetBootFields RAMStencilGrade.
Import ListNotations.
Definition grade_size z:=bits z+scale z+4.
Lemma count_grade z:NetRateAlgebra.words z<2^grade_size z.
Proof. unfold grade_size,scale,records;pose proof(covers(NetRateAlgebra.words z/4+1));pose proof(Nat.div_mod(NetRateAlgebra.words z)4 ltac:(lia));pose proof(Nat.mod_upper_bound(NetRateAlgebra.words z)4 ltac:(lia));
 assert(E:2^(scan_depth(NetRateAlgebra.words z/4+1)+2)<=2^(bits z+(scan_depth(NetRateAlgebra.words z/4+1)+5)+4))by(apply Nat.pow_le_mono_r;lia);rewrite Nat.pow_add_r in E;cbn [Nat.pow] in E;lia. Qed.
Lemma fields_fit z:RAMStencilGrade.fields [false](grade_size z)[NetRateAlgebra.words z] /\
 RAMStencilGrade.fields [false;false;true](grade_size z)[records z;NetRateAlgebra.words z;bits z].
Proof. pose proof(count_grade z)as W;pose proof(unary_exp(grade_size z))as U;assert(B:bits z<=grade_size z)by(unfold grade_size;lia);
 assert(N:records z<=NetRateAlgebra.words z)by(unfold records;apply Nat.div_le_upper_bound;lia);
 split;intros j;destruct j as [|[|[|[|j]]]];cbn [nth measured];unfold measured;split;intros;try discriminate;lia. Qed.
Definition allowance c:=6*(c+1).
Lemma admissible_input c n:admissible(allowance c)(Size n(NetBits.width c n)(Nat.log2_up n)).
Proof. split;[|apply padded_capacity]. unfold bits,records,allowance;rewrite width_spec;pose proof(covers(n/4));pose proof(Nat.div_mod n 4 ltac:(lia));pose proof(Nat.mod_upper_bound n 4 ltac:(lia));
 assert(Pos:0<2^scan_depth(n/4))by(apply Nat.neq_0_lt_0,Nat.pow_nonzero;lia);
 assert(Hi:S n<=2^(scan_depth(n/4)+3))by(rewrite Nat.pow_add_r;cbn [Nat.pow];lia);
 assert(D:Nat.log2(S n)<=scan_depth(n/4)+3)by(apply Nat.log2_le_mono in Hi;rewrite Nat.log2_pow2 in Hi by lia;exact Hi);
 change(4+c*S(Nat.log2(S n))<=6*(c+1)*(scan_depth(n/4)+5));nia. Qed.
Definition tally z:=100*(height z+bits z+5)^2.
Definition compile_charge a mode f z:=let p:=ports a z in extra a mode z+p+6+((p+3)^2+20)*f(grade_size z).
Definition controller a mode p q f z:=p(grade_size z)+q(grade_size z)+compile_charge a mode f z+10.
Definition round_charge a mode p q f z:=tally z+controller a mode p q f z+fee a mode z.
Definition work_charge a mode p q f z:=2^height z*tally z+controller a mode p q f z+2^total_height a mode z*fee a mode z.
Lemma poly_at c f g:polynomial f->NetRateAlgebra.small c g->NetRateAlgebra.small c(fun z=>f(g z)).
Proof. intros [K [d H]] G;eapply cut with(g:=fun z=>K*(1+g z)^d);[apply multiplying;[apply fixed|apply raised,adding;[apply fixed|exact G]]|intros z _;apply H]. Qed.
Lemma charges c a mode p q f:polynomial p->polynomial q->polynomial f->NetRateAlgebra.small c(round_charge a mode p q f) /\wide c mode(work_charge a mode p q f).
Proof. intros P Q F;destruct(shape_small c)as [_ [B _]];pose proof(input_height c)as H;pose proof(small_fee a c mode)as Fee.
 assert(G:NetRateAlgebra.small c grade_size)by(unfold grade_size;apply adding;[apply adding;[exact B|apply unit]|apply fixed]).
 assert(T:NetRateAlgebra.small c tally)by(unfold tally;apply multiplying;[apply fixed|apply raised,adding;[apply adding;assumption|apply fixed]]).
 assert(Ports:NetRateAlgebra.small c(ports a))by(unfold ports;apply adding;[apply fixed|apply multiplying;[apply fixed|apply raised,unit]]).
 assert(Extra:NetRateAlgebra.small c(extra a mode))by(eapply cut with(g:=total_height a mode);[apply physical_height|intros z _;unfold total_height;lia]).
 assert(Comp:NetRateAlgebra.small c(compile_charge a mode f)). { unfold compile_charge;apply adding;[apply adding;[apply adding;assumption|apply fixed]|apply multiplying;[apply adding;[apply raised,adding;[exact Ports|apply fixed]|apply fixed]|now apply poly_at]]. }
 assert(Control:NetRateAlgebra.small c(controller a mode p q f))by(unfold controller;apply adding;[apply adding;[apply adding;now apply poly_at|exact Comp]|apply fixed]).
 split;[unfold round_charge;apply adding;[apply adding;assumption|exact Fee]|unfold work_charge;apply wide_plus;[apply wide_plus;[apply wide_mul;[apply input_wide|exact T]|now apply any_small]|apply wide_mul;[apply padded_lanes|exact Fee]]]. Qed.
