From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import PRAMScan PRAMProgram PRAMState MachineRun RadixMachine FrameDriver PRAMTables
 PRAMExpressions PRAMColumns PRAMKernels PRAMMatrix PRAMController PRAMControllerBounds.
Import ListNotations.

Lemma reduction_preserves n src buf dst s p:p<>buf->p<>dst->forall i,run (conjunction n src buf dst) s p i=s p i.
Proof. intros B D i;unfold conjunction;cbn [List.app run];rewrite run_app;cbn [run];rewrite untouched by exact D;
 rewrite other_scans by exact B;now rewrite untouched by exact B. Qed.
Lemma reduction_cost n src buf dst:let cs:=conjunction n src buf dst in
 effort cs<=(n+1)*(32*(scan_depth n+2)) /\time cs<=32*(scan_depth n+2).
Proof. intro cs;unfold cs,conjunction;
 repeat match goal with |-context[effort (?xs++?ys)]=>destruct (append_charge xs ys) as [W T];rewrite W,T;clear W T end;
 cbn [time effort negate_cmd all_cmd width lane_program budget expression_bound eqE beforeE minusE Nat.max];destruct (scan_charge n buf (scan_depth n));nia. Qed.
Definition final_column:=[atrow 1 333 (mul (load 331 (lit 0)) (load 332 (lit 0)))].
Lemma final_pass M:1<=M->pass M (tariff final_column) final_column.
Proof. intro B;fixed_pass. Qed.
Lemma final_flag m:let cs:=command_list 340 final_column in
 Forall legal_stage (history cs m) /\run cs m 333 0=m 331 0*m 332 0.
Proof. intros cs;destruct (final_pass 1 ltac:(lia)) as [S _];
 destruct (kernels_run 340 final_column m m S ltac:(intros p P i;reflexivity)) as [G E];fold cs in G,E;split;auto;
 rewrite E by lia;unfold final_column;cbn [semantics];rewrite at_self by lia;reflexivity. Qed.
Theorem controller_answer mode n q a cap fresh stepcap s:let ks:=schedule mode n q a cap fresh stepcap in let z:=semantics ks s in
 let cs:=execute mode n q a cap fresh stepcap in let out:=run cs s 333 0 in
 Forall legal_stage (history cs s) /\(out=0 \/out=1) /\
 (out=1<->(forall i,i<q->z 279 i<>0) /\(forall i,i<n->z 277 i<>0)).
Proof.
 intros ks z cs out;set (prefix0:=command_list 340 ks);set (u:=run prefix0 s);
 set (c:=conjunction q 279 330 331);set (v:=run c u);set (d:=conjunction n 277 330 332);set (last:=run d v).
 destruct (pass_schedule mode n q a cap fresh stepcap) as [K _];fold ks in K;
 destruct (kernels_run 340 ks s s K ltac:(intros p P i;reflexivity)) as [L A];fold prefix0 u z in L,A.
 destruct (conjunction_run q 279 330 331 u) as [C [_ [_ [V U]]]];fold c v in C,V,U;
 destruct (conjunction_run n 277 330 332 v) as [D [_ [_ [H J]]]];fold d last in D,H,J.
 assert (First:last 331 0=v 331 0) by (unfold last,d;apply reduction_preserves;lia).
 assert (Second:forall i,v 277 i=u 277 i) by (unfold v,c;apply reduction_preserves;lia).
 pose proof (final_flag last) as [F G];cbv zeta in G;rewrite First in G.
 assert (All:cs=prefix0++c++d++command_list 340 final_column) by reflexivity.
 assert (O:out=v 331 0*last 332 0) by (unfold out;rewrite All,!run_app;exact G).
 split;[rewrite All,!history_app;repeat rewrite Forall_app;auto|];rewrite O;split.
 - destruct U,J;rewrite H0,H1;auto.
 - split.
   + intro P;assert (One:v 331 0=1 /\last 332 0=1) by (destruct U,J;nia);
     destruct One as [E N];split;intros i I.
     * rewrite <-(A 279 ltac:(lia));exact (proj1 V E i I).
     * rewrite <-(A 277 ltac:(lia)),<-Second;exact (proj1 H N i I).
   + intros [X Y];assert (P:v 331 0=1) by (apply V;intros i I;rewrite A by lia;apply X,I).
     assert (N:last 332 0=1) by (apply H;intros i I;rewrite Second,A by lia;apply Y,I);now rewrite P,N.
Qed.
Definition controller_fee mode:=schedule_fee mode+64+tariff final_column.
Theorem controller_cost mode n q a cap fresh stepcap:let M:=width_limit mode n q a cap fresh stepcap in
 let cs:=execute mode n q a cap fresh stepcap in let rate:=controller_fee mode*(scan_depth M+2) in
 effort cs<=(M+1)*rate /\time cs<=rate.
Proof.
 intros M cs rate;set (ks:=schedule mode n q a cap fresh stepcap);destruct (pass_schedule mode n q a cap fresh stepcap) as [_ [F D]];fold ks M in D,F;
 destruct (kernel_bounds 340 M ks F) as [W T];pose proof (reduction_cost q 279 330 331) as [A B];pose proof (reduction_cost n 277 330 332) as [C E];
 destruct (final_pass 1 ltac:(lia)) as [_ [Width _]];destruct (kernel_bounds 340 1 final_column Width) as [G H];
 assert (Fin:duration final_column=tariff final_column) by reflexivity;rewrite Fin in G,H;
 assert (Q:q<=M) by (unfold M,width_limit;lia);assert (N:n<=M) by (unfold M,width_limit;lia);
 pose proof (scan_depth_mono q M Q) as R;pose proof (scan_depth_mono n M N) as S;
 change cs with (command_list 340 ks++conjunction q 279 330 331++conjunction n 277 330 332++command_list 340 final_column);
 repeat match goal with |-context[effort (?xs++?ys)]=>destruct (append_charge xs ys) as [W0 T0];rewrite W0,T0;clear W0 T0 end;
 unfold rate,controller_fee;split;nia.
Qed.
