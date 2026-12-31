From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetBounds NetScheduleBound NetStore NetFrameWidth NetFiniteRun.
From PTSrk.ExplicitPTS Require Import PRAMScan PRAMProgram PRAMState PRAMTables PRAMExpressions PRAMColumns PRAMKernels RangeMachine PRAMController PRAMControllerBounds PRAMControllerRun.
Import ListNotations.
Lemma source_app xs ys: source_size(xs++ys)=source_size xs+source_size ys.
Proof. induction xs;cbn [source_size List.app];lia. Qed.
Lemma commands_count cs:length cs<=source_size cs.
Proof. induction cs;cbn [length source_size];lia. Qed.
Lemma column_source n e:forall d,source_size(PRAMExpressions.compile n d e)<=30*PRAMExpressions.size e.
Proof. induction e;intro d;cbn [PRAMExpressions.compile PRAMExpressions.size];repeat rewrite source_app;
 cbn [source_size map2 lane_program program_size expression_size L R];try specialize(IHe d);try specialize(IHe1 d);try specialize(IHe2(S d));lia. Qed.
Lemma scan_source n p k:source_size(scan_commands n p k)<=32*k.
Proof. induction k;cbn [scan_commands];[cbn;lia|rewrite source_app;cbn [source_size add_round lane_program scan_code program_size expression_size ltE minusE plusE];lia]. Qed.
Lemma search_source k:program_size(RangeMachine.search k)<=40*k+3.
Proof. induction k;cbn [RangeMachine.search program_size expression_size ltE plusE minusE];lia. Qed.
Lemma kernel_source scratch k:source_size(PRAMKernels.code scratch k)<=8*PRAMKernels.ticks k.
Proof. destruct k as [[n dst e]|n p|q n key sorted dst];cbn [PRAMKernels.code ticks].
 - unfold PRAMColumns.code;cbn [count formula];rewrite source_app;pose proof(column_source n e scratch);
   change(source_size(PRAMExpressions.compile n scratch e)+14<=8*(8*PRAMExpressions.size e+4));lia.
 - pose proof(scan_source n p (scan_depth n));lia.
 - cbn [source_size bounds lane_program program_size expression_size];pose proof(search_source(S(scan_depth n)));lia. Qed.
Lemma all_sources scratch ks:source_size(command_list scratch ks)<=8*duration ks.
Proof. induction ks;[cbn;lia|];change(source_size(PRAMKernels.code scratch a++command_list scratch ks)<=8*(ticks a+duration ks));rewrite source_app;pose proof(kernel_source scratch a);lia. Qed.
Lemma reduction_source n src buf dst:source_size(conjunction n src buf dst)<=64*(scan_depth n+2).
Proof. unfold conjunction;rewrite !source_app;cbn [source_size negate_cmd all_cmd lane_program program_size expression_size eqE beforeE minusE];
  pose proof(scan_source n buf (scan_depth n));lia. Qed.
Theorem source_program mode n q arena cap fresh steps:let M:=width_limit mode n q arena cap fresh steps in
 let cs:=execute mode n q arena cap fresh steps in source_size cs<=
 (8*schedule_fee mode+128+8*tariff final_column)*(scan_depth M+2).
Proof. intros M cs;set(ks:=schedule mode n q arena cap fresh steps).
 destruct(pass_schedule mode n q arena cap fresh steps)as [_ [_ T]];fold ks M in T.
 change cs with (command_list 340 ks++conjunction q 279 330 331++conjunction n 277 330 332++command_list 340 final_column);
 rewrite !source_app;pose proof(all_sources 340 ks);pose proof(all_sources 340 final_column);
 pose proof(reduction_source q 279 330 331);pose proof(reduction_source n 277 330 332).
 assert(N:n<=M /\q<=M) by(unfold M,width_limit;lia);destruct N as [N Q].
 pose proof(scan_depth_mono n M N);pose proof(scan_depth_mono q M Q).
 assert (Fin:duration final_column=tariff final_column) by reflexivity;rewrite Fin in *;nia. Qed.
Definition fits ports width c:=ports_ok ports c /\PRAMState.width c<=width.
Lemma widen_fits p u n m c:p<=u->n<=m->fits p n c->fits u m c.
Proof. intros P N [[F D] W];split;[split;[intros s;specialize(F s);lia|lia]|lia]. Qed.
Lemma map_fits n l r dst e p:l<p->r<p->dst<p->Forall(fits p n)[map2 n l r dst e].
Proof. intros L R D;constructor;[|constructor];unfold fits,ports_ok,src,map2;cbn [left_port right_port PRAMState.destination PRAMState.width];split;[split;[intros [];cbn;lia|exact D]|lia]. Qed.
Lemma larger_ops p u n cs:p<=u->Forall(fits p n)cs->Forall(fits u n)cs.
Proof. intros B G;eapply Forall_impl;[|exact G];intros a;apply widen_fits;lia. Qed.
Lemma bounded_compile n e:forall scratch, safe scratch e->Forall(fits(S(scratch+PRAMExpressions.size e))n)(PRAMExpressions.compile n scratch e).
Proof.
 induction e as [x| |p e IH|e IH|op a IH b J];intros d Safe;cbn [PRAMExpressions.compile PRAMExpressions.size safe] in *;try(apply map_fits;lia).
 - destruct Safe as [P E];apply Forall_app;split;[eapply larger_ops;[|exact(IH d E)];lia|apply map_fits;lia].
 - apply Forall_app;split;[eapply larger_ops;[|exact(IH d Safe)];lia|apply map_fits;lia].
 - destruct Safe as [A B];rewrite !Forall_app;split;[|split].
   + eapply larger_ops;[|exact (IH d A)];lia.
   + eapply larger_ops;[|exact (J(S d)(lift_safe d b B))];lia.
   + apply map_fits;lia. Qed.
Lemma scan_fits n p k m:p<m ->Forall(fits m n)(scan_commands n p k).
Proof. intro P;induction k;cbn [scan_commands];[constructor|apply Forall_app;split;[exact IHk|]];constructor;[|constructor].
  unfold fits,ports_ok,src,add_round;cbn [PRAMState.width left_port right_port PRAMState.destination];split;[split;[intros [];cbn;lia|lia]|lia]. Qed.
Lemma kernel_ports scratch k:safe_kernel scratch k->Forall(fits(S(scratch+ticks k))(fan k))(PRAMKernels.code scratch k).
Proof. destruct k as [[n dst e]|n p|q n key sorted dst];cbn [safe_kernel PRAMKernels.code ticks fan allowed count weight formula port].
 - intros [D G];change(dst<scratch) in D;change(Forall(fits(S(scratch+(8*size e+4)))n)(PRAMExpressions.compile n scratch e++[map2 n scratch scratch dst L]));apply Forall_app;split.
   + eapply larger_ops;[|exact(bounded_compile n e scratch G)];lia.
   + apply map_fits;lia.
 - intros P;apply scan_fits;lia.
 - intros [A [B C]];constructor;[|constructor];unfold fits,ports_ok,src,bounds;cbn [PRAMState.width left_port right_port PRAMState.destination];
     split;[split;[intros [];cbn;lia|lia]|lia]. Qed.
Lemma sequence_ports scratch ks M: Forall(safe_kernel scratch)ks->Forall(fun k=>fan k<=M)ks->
 Forall(fits(S(scratch+duration ks))M)(command_list scratch ks).
Proof. induction 1 as [|k ks Safe Ok IH];intros F;[constructor|];inversion F as [|a tl F0 F1];subst;specialize(IH F1).
 change(Forall(fits(S(scratch+(ticks k+duration ks)))M)(PRAMKernels.code scratch k++command_list scratch ks)).
 apply Forall_app;split;[eapply Forall_impl;[|apply kernel_ports;exact Safe]|eapply Forall_impl;[|exact IH]];intros a;apply widen_fits;lia. Qed.
Lemma reduction_ports n src buf dst p:src<p->buf<p->dst<p->Forall(fits p (S n))(conjunction n src buf dst).
Proof. intros A B C;unfold conjunction;repeat rewrite Forall_app;split;[|split].
 - constructor;[|constructor];unfold fits,ports_ok,NetStore.src,negate_cmd;cbn [left_port right_port PRAMState.destination PRAMState.width];split;[split;[intros [];cbn;lia|lia]|lia].
 - eapply Forall_impl;[|apply scan_fits,B];intros a;apply widen_fits;lia.
 - constructor;[|constructor];unfold fits,ports_ok,NetStore.src,all_cmd;cbn [left_port right_port PRAMState.destination PRAMState.width];split;[split;[intros [];cbn;lia|lia]|lia]. Qed.
Lemma allocated_dimensions p m cs a:0<m->a<p->Forall(fits p m)cs->used_ports a cs<=p /\max_width cs<=m.
Proof. intros M A;induction 1 as [|c tl [[Live Dest] Width] F [P N]];cbn [used_ports max_width fold_right];[lia|].
 fold (used_ports a tl) (max_width tl);specialize(Live LeftBank)as L;specialize(Live RightBank)as R;cbn [src]in L,R;lia. Qed.
Definition port_limit mode M:=341+(schedule_fee mode+tariff final_column)*(scan_depth M+2).
Theorem controller_dimensions mode n q arena cap fresh steps:let M:=width_limit mode n q arena cap fresh steps in
 let cs:=execute mode n q arena cap fresh steps in used_ports 333 cs<=port_limit mode M /\max_width cs<=M+1.
Proof. intros M cs;set(ks:=schedule mode n q arena cap fresh steps).
 destruct(pass_schedule mode n q arena cap fresh steps)as [S [F D]];fold ks M in S,F,D.
 pose proof(sequence_ports 340 ks M S F)as Main;destruct(final_pass 1 ltac:(lia))as [S' [F' D']];
 pose proof(sequence_ports 340 final_column 1 S' F')as Final.
 assert(Fin:duration final_column=tariff final_column)by reflexivity;rewrite Fin in Final.
 assert(P:341<=port_limit mode M /\Datatypes.S(340+duration ks)<=port_limit mode M /\Datatypes.S(340+tariff final_column)<=port_limit mode M).
 { unfold port_limit;rewrite Nat.mul_add_distr_r;assert(tariff final_column<=tariff final_column*(scan_depth M+2))
      by(rewrite <-(Nat.mul_1_r(tariff final_column))at 1;apply Nat.mul_le_mono_l;lia);lia. }
 assert(N:n<=M /\q<=M) by(unfold M,width_limit;lia);apply allocated_dimensions;[lia|lia|].
 change cs with (command_list 340 ks++conjunction q 279 330 331++conjunction n 277 330 332++command_list 340 final_column).
 repeat rewrite Forall_app;split;[|split;[|split]].
 - eapply Forall_impl;[|exact Main];intros a;apply widen_fits;lia.
 - eapply Forall_impl;[|apply(reduction_ports q 279 330 331 341);lia];intros a;apply widen_fits;lia.
 - eapply Forall_impl;[|apply(reduction_ports n 277 330 332 341);lia];intros a;apply widen_fits;lia.
 - eapply Forall_impl;[|exact Final];intros a;apply widen_fits;lia. Qed.
