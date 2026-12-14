From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import PRAMScan PRAMProgram PRAMState MachineRun RecordCodec NetPrepShape NetFrontShape NetForestShape NetRankShape NetWidthAnalysis NetFormWidth NetAdditive NetPrecision NetStore NetScheduleBound NetFiniteRun NetKernelBudget NetControllerLiterals NetFleetWidth NetFleetPeak
 PRAMVerifierWidth PRAMTreeFrontWidth PRAMTreeScopeWidth PRAMTreePrecision TreeLandmarks TreeScopeDriver RAMCompactPreparation RAMPreparedTree RAMEraseNet PRAMGated.
From PTSrk.ExplicitPTS Require PRAMCompactMachine PRAMTreeMachine.
Import ListNotations.
Record bounds:=Bounds {banks:nat;lanes:nat;nodes:nat;peak:nat}.
Definition covers_run h b cs S:=Forall(NetKernelBudget.fits(banks S)(lanes S))cs /\source_size cs<=nodes S /\bounded_run h b cs(peak S).
Definition add a b:=Bounds (banks a+banks b)(lanes a+lanes b)(nodes a+nodes b)(Nat.max(peak a)(peak b)).
Lemma through h b cs tail u v:covers_run h b cs u->covers_run h (flow h b cs)tail v->covers_run h b(cs++tail)(add u v).
Proof. intros [F [N W]] [G [T Z]];unfold covers_run;cbn [add banks lanes nodes peak];rewrite Forall_app,source_app;split;[split|split].
 - eapply Forall_impl;[|exact F];intro c;apply widen_fits;lia.
 - eapply Forall_impl;[|exact G];intro c;apply widen_fits;lia.
 - lia.
 - apply budget_app with(U:=peak u);[exact W|eapply budget_grows;[apply Nat.le_max_r|exact Z]|apply Nat.le_max_l]. Qed.
Lemma static_compact_time words bits:time(RAMCompactPreparation.program words bits)<=RAMCompactPreparation.time_bound(words/4)bits.
Proof. set(ws:=repeat 0 words);set(m:=fun _:nat=>PRAMProgram.array ws);destruct(RAMCompactPreparation.from_words ws bits m ltac:(intro i;reflexivity))as [_ [_ [_ T]]].
 assert(N:length(records ws)=words/4)by(unfold records,ws;now rewrite length_map,length_seq,repeat_length);rewrite N in T;unfold ws in T;now rewrite repeat_length in T. Qed.
Definition compact_bound n bits A B:=let time:=RAMCompactPreparation.time_bound n bits in Bounds (stage_ports n)(stage_lanes n bits)
 ((forest_nodes(scan_depth n)+300)*time)(B+A*time).
Lemma compact_part words bits h b A B:h<=A->literal_width(words/4)bits<=A->A<=B->all_small B b ->
 covers_run h b(RAMCompactPreparation.program words bits)(compact_bound(words/4)bits A B).
Proof. intros H W AB Small;destruct(compact_preparation words bits h b A B H W AB Small)as [F [N L]];
 pose proof(static_compact_time words bits)as T;split;[exact F|split;[cbn [compact_bound nodes];eapply Nat.le_trans;[exact N|apply Nat.mul_le_mono_l,T]|]];
 cbn [compact_bound peak];eapply budget_grows;[|exact L];apply Nat.add_le_mono_l,Nat.mul_le_mono_l,T. Qed.
Definition mark_bound n A B:=let k:=scan_depth n in Bounds(PRAMTreeFrontWidth.ports n k)(PRAMTreeFrontWidth.lanes n k)(load_size n k)(PRAMTreeFrontWidth.peak n A B).
Definition scope_bound n A B:=Bounds(321+TreeScopeDriver.per_lane)(S n)(8*TreeScopeDriver.per_lane+64*(scan_depth n+2))(PRAMTreeScopeWidth.limit n A B).
Definition tree_bound n bits A B:=let x:=mark_bound n A B in let y:=compact_bound n bits A (A+peak x) in add x(add y(scope_bound n A(A+peak y))).
Lemma tree_part words bits h b A B:let n:=words/4 in h<=A->literal_width n bits<=A->A<=B->all_small B b->
 covers_run h b(RAMPreparedTree.program words bits)(tree_bound n bits A B).
Proof. intros n H W AB Small;set(k:=scan_depth n);set(x:=mark_bound n A B);set(y:=compact_bound n bits A(A+peak x));
 assert(One:1<=A)by(unfold literal_width in W;lia);pose proof(literal_limits n bits)as [L _];fold k in L;
 assert(Word:forest_words k<2^A)by(eapply Nat.lt_le_trans;[exact L|apply Nat.pow_le_mono_r;lia]);
 assert(I:immediate_limit n<=forest_words k)by(change(n+2^k+100<=512*(2^k+1)+2^(k+k+2));pose proof(covers n)as NN;change(n<=2^k)in NN;lia).
 destruct(mark_shape words k (Nat.le_refl k))as [F Z];pose proof(mark_precision words k h b A B (Nat.le_refl k) H One Word AB Small)as V.
 assert(X:covers_run h b(mark words)x)by(exact(conj F(conj Z V))).
 set(b1:=flow h b(mark words));assert(M:all_small (A+peak x)b1)by(intro p;pose proof(proj2 V p);change (b1 p<=peak x)in H0;lia).
 assert(Exact:4*n/4=n)by(rewrite Nat.mul_comm;apply Nat.div_mul;lia).
 pose proof(compact_part(4*n)bits h b1 A (A+peak x) H ltac:(now rewrite Exact) ltac:(lia) M)as Y;rewrite Exact in Y;fold y in Y.
 set(b2:=flow h b1(RAMCompactPreparation.program(4*n)bits));assert(M2:all_small (A+peak y)b2)by(intro p;pose proof(proj2(proj2(proj2 Y))p);change(b2 p<=peak y)in H0;lia).
 pose proof(scope_precision n h b2 A (A+peak y) H One ltac:(lia) ltac:(lia) M2)as Sc;destruct(scope_shape n)as [SF SZ].
 unfold RAMPreparedTree.program,tree_bound;fold n x y;eapply through;[exact X|eapply through;[exact Y|exact(conj SF(conj SZ Sc))]]. Qed.
Definition raw (mode:bool) words bits:=if mode then PRAMTreeMachine.program words bits else PRAMCompactMachine.program words bits.
Definition frontbound (mode:bool) n bits A B:=if mode then tree_bound n bits A B else compact_bound n bits A B.
Definition final_bound mode n h B:=let M:=PRAMVerifierWidth.width_limit mode n in Bounds (PRAMVerifierWidth.ports mode M)(M+1)(PRAMVerifierWidth.text_size mode M)
 (PRAMVerifierWidth.result_width mode M (initial_width h M) B).
Definition overall mode n bits h I:=let M:=PRAMVerifierWidth.width_limit mode n in let A:=literal_width n bits+initial_width h M in
 let pre:=frontbound mode n bits A(A+I) in add pre(final_bound mode n h(A+peak pre)).
Theorem measured_pipeline (mode:bool) words bits h I b:all_small I b->let n:=words/4 in covers_run h b(raw mode words bits)(overall mode n bits h I).
Proof. intros Small n;set(M:=PRAMVerifierWidth.width_limit mode n);set(A:=literal_width n bits+initial_width h M);set(B:=A+I).
 set(pre:=frontbound mode n bits A B);set(cs:=if mode then RAMPreparedTree.program words bits else RAMCompactPreparation.program words bits).
 assert(W:h<=A /\ literal_width n bits<=A /\A<=B)by(unfold B,A,initial_width;lia).
 assert(F:all_small B b)by(intro p;specialize(Small p);unfold B;lia).
 assert(P:covers_run h b cs pre)by(destruct mode;unfold cs,pre,frontbound;[apply tree_part|apply compact_part];tauto).
 set(s:=flow h b cs);assert(Small':all_small (A+peak pre)s)by(intro p;pose proof(proj2(proj2(proj2 P))p);change(s p<=peak pre)in H;lia).
 pose proof(PRAMVerifierWidth.precision mode n h s (A+peak pre)ltac:(unfold A;fold M;lia) Small')as Z;destruct(PRAMVerifierWidth.shape mode n)as [Fit Size].
 assert(E:raw mode words bits=cs++PRAMGated.program mode n)by(destruct mode;reflexivity).
 rewrite E;unfold overall;fold M A B pre;apply through;[exact P|exact(conj Fit(conj Size Z))]. Qed.
