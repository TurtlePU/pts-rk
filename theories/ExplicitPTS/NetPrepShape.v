From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RAMForestDriver RAMForestScope RankDriver RAMCompactPreparation RAMEraseDriver RAMEraseNet RAMStaticCode RAMScaledWidth PRAMScan PRAMProgram PRAMState MachineRun
 NetFrontShape NetForestShape NetRankShape NetWidthAnalysis NetFormWidth NetAdditive NetPrecision NetStore NetScheduleBound NetFiniteRun NetKernelBudget.
Import ListNotations.
Definition front words:=let n:=words/4 in preprocess words Framing.library++scope n++RankDriver.program n(scan_depth n).
Lemma front_rows words:Forall(front_row(scan_depth(words/4)))(front words).
Proof. unfold front;rewrite !Forall_app;split;[apply prepared_rows|split;[apply scope_rows|apply rank_rows]];auto using covers. Qed.
Definition stage_ports n:=S(forest_ports(scan_depth n))+308.
Definition stage_lanes n bits:=forest_lanes(scan_depth n)+envelope n (4+bits)(S n).
Definition literal_width n bits:=20+2*scan_depth n+bits.
Lemma forest_word_bits k:forest_words k<2^(12+2*k).
Proof. unfold forest_words;replace (2*k)with(k+k) by lia;rewrite !Nat.pow_add_r;change(2^12)with(4*1024);change(2^2)with 4;
 assert(0<2^k)by(apply Nat.neq_0_lt_0,Nat.pow_nonzero;lia);set(u:=2^k)in *;clearbody u;nia. Qed.
Lemma literal_limits n bits:forest_words(scan_depth n)<2^literal_width n bits /\envelope n (4+bits)(S n)<2^literal_width n bits.
Proof. split;[eapply Nat.lt_le_trans;[apply forest_word_bits|apply Nat.pow_le_mono_r;unfold literal_width;lia]|
 eapply Nat.lt_le_trans;[apply precision_bits|apply Nat.pow_le_mono_r;unfold literal_width;lia]]. Qed.
Lemma separate words bits:let n:=words/4 in RAMCompactPreparation.program words bits=front words++RAMEraseDriver.driver n (4+bits)(S n).
Proof. intro n;unfold RAMCompactPreparation.program,front;fold n;now rewrite !app_assoc. Qed.
Theorem compact_preparation words bits h b A B:let n:=words/4 in let k:=scan_depth n in let cs:=RAMCompactPreparation.program words bits in
 h<=A->literal_width n bits<=A->A<=B->all_small B b ->
 Forall(fits(stage_ports n)(stage_lanes n bits))cs /\source_size cs<=(forest_nodes k+300)*time cs /\bounded_run h b cs(B+A*time cs).
Proof. intros n k cs H L Start Initial;set(fr:=front words);set(ar:=RAMEraseDriver.driver n(4+bits)(S n));set(K:=envelope n(4+bits)(S n)).
 assert(C:cs=fr++ar)by apply separate;rewrite C,source_app,(proj2(append_charge _ _));pose proof(front_rows words)as F;fold n k fr in F.
 pose proof(certified n (4+bits)(S n))as E;fold K ar in E;destruct(shape_cost _ _ _ _ fr F)as [_ [_ T]];pose proof(pass_source _ _ _ E)as U.
 assert(Lin:linear_code(fr++ar)). { apply Forall_app;split;[eapply Forall_impl;[|exact F];intros x [_ [_ [_ [_ [_ [_ X]]]]]];exact X|exact(pass_linear _ _ _ E)]. }
 destruct(literal_limits n bits)as [Fl El];fold k K in Fl,El;assert(Up:2^literal_width n bits<=2^A)by(apply Nat.pow_le_mono_r;lia).
 assert(Imm:literal_bound(fr++ar) A). { apply Forall_app;split;[eapply Forall_impl;[|exact F];intros x [_ [_ [_ [_ [Lit _]]]]];cbn;lia|apply(pass_literals _ _ _ _ E);lia]. }
 split;[|split].
 - apply Forall_app;split.
   + eapply Forall_impl;[|exact F];intros c [W [D [R [U0 _]]]];unfold fits,NetFrameWidth.ports_ok,stage_ports,stage_lanes;fold k K;split;[split;[intros [];cbn [src];lia|lia]|lia].
   + eapply Forall_impl;[|exact(pass_fits _ _ _ E)];intros c;apply widen_fits;unfold stage_ports,stage_lanes;fold k K;lia.
 - rewrite Nat.mul_add_distr_l;apply Nat.add_le_mono;[eapply Nat.le_trans;[exact T|]|eapply Nat.le_trans;[exact U|]];apply Nat.mul_le_mono_r;lia.
 - rewrite <-(proj2(append_charge _ _));apply linear_run;try assumption;unfold literal_width in L;lia. Qed.
