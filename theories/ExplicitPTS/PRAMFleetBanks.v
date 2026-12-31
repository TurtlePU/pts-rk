From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import PRAMScan PRAMProgram PRAMState PRAMExpressions PRAMColumns PRAMKernels PRAMMatrix
 PRAMController PRAMControllerBounds PRAMControllerData PRAMControllerRun PRAMFleetDriver RequestLayout FrameDriver RAMEraseDriver MachineRun.
Import ListNotations.
Local Opaque PRAMState.run PRAMKernels.step PRAMKernels.semantics.

Lemma schedule_keeps mode n q size cap fresh stepcap s:
 below 211 (semantics (schedule mode n q size cap fresh stepcap) s) s.
Proof.
 intros p P i;rewrite schedule_steps,steps_keeps by lia.
 exact (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (register_flow mode n q size cap fresh s p (or_introl P) i))))))).
Qed.
Lemma last_keeps s:below 211 (run (command_list 340 final_column) s) s.
Proof.
 intros p P i;pose proof (proj1 (final_pass 1 ltac:(lia))) as Safe;
 destruct (kernels_run 340 final_column s s Safe ltac:(intros t T j;reflexivity)) as [_ K];
 rewrite K by lia;unfold final_column;change (step (atrow 1 333 (mul (load 331 (lit 0)) (load 332 (lit 0)))) s p i=s p i);
 apply at_other;lia.
Qed.
Theorem execute_keeps mode n q size cap fresh stepcap s:
 below 211 (run (execute mode n q size cap fresh stepcap) s) s.
Proof.
 intros p P i;set (ks:=schedule mode n q size cap fresh stepcap);set (c:=command_list 340 ks);
 pose proof (proj1 (pass_schedule mode n q size cap fresh stepcap)) as Safe;fold ks in Safe;
 destruct (kernels_run 340 ks s s Safe ltac:(intros t T j;reflexivity)) as [_ K];fold c in K;
 change (run (c++conjunction q 279 330 331++conjunction n 277 330 332++command_list 340 final_column) s p i=s p i);
 rewrite !run_app,last_keeps,!reduction_preserves,K by lia;apply schedule_keeps,P.
Qed.
Theorem fleet_total mode n s:let cs:=PRAMFleetDriver.program mode n in
 Forall legal_stage (history cs s) /\(run cs s 333 0=0 \/run cs s 333 0=1) /\below 211 (run cs s) s.
Proof.
 intro cs;destruct (controller_answer mode n (RequestLayout.lanes mode n) (size_for n) (10*(n+1)) (10*(n+1)) n s) as [L [B _]];
 split;[exact L|split;[exact B|apply execute_keeps]].
Qed.
