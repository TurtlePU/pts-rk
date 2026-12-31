From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetVector PRAMProgram PRAMState PRAMScan PRAMExpressions PRAMColumns PRAMKernels PRAMMatrix
 PRAMController PRAMControllerRun RequestLayout RequestMachine PRAMFleetDriver PRAMNamedVerifier PRAMGated PRAMFinalGate
 PRAMSourceTape PRAMStencil PRAMCommandStencil PRAMFormStencil PRAMKernelStencil PRAMQuotedSchedule PRAMRequestWidth.
Import ListNotations.

Definition requests mode:{p:family|forall n rest,PRAMKernelStencil.denote (n::rest) p=PRAMRequestWidth.phases mode n}.
Proof.
 destruct mode;eexists;intros n rest;lazymatch goal with |-PRAMKernelStencil.denote _ ?f = ?source=>
 let ks:=eval cbv beta iota zeta delta -[Nat.add Nat.sub Nat.mul Nat.div Nat.pow Nat.sqrt PRAMScan.scan_depth PRAMMatrix.shift PRAMProbeLevels.levels PRAMExpressions.choose] in source in
 let p:=list_shape n ks in unify f p;reflexivity end.
Defined.
Definition req mode:=template (constant 340) (proj1_sig (requests mode)).
Lemma req_at mode n rest v:build (req mode) (n::rest) v=PRAMSourceTape.commands (RequestMachine.program mode n).
Proof. unfold req;rewrite generated,(proj2_sig (requests mode)),<-phase_program;reflexivity. Qed.
Definition result flag p:=PRAMStencil.fixed (PRAMSourceTape.commands (command_list 340 (if flag:bool then PRAMFinalGate.gate p else final_column))).
Definition q (tree:bool):=if tree then plus (times (constant 5) (input 0)) (constant 1) else times (constant 4) (input 0).
Definition after_rows tree:=join (conjunction (q tree) (constant 279) (constant 330) (constant 331))
 (join (conjunction (input 0) (constant 277) (constant 330) (constant 332)) (result false tree)).
Definition fleet tree:=join (PRAMQuotedSchedule.source tree) (after_rows tree).
Lemma after_at tree n rest v:build (after_rows tree) (n::rest) v=PRAMSourceTape.commands
 (PRAMState.conjunction (RequestLayout.lanes tree n) 279 330 331++PRAMState.conjunction n 277 330 332++command_list 340 final_column).
Proof. assert (Q:read (n::rest) (q tree)=RequestLayout.lanes tree n) by (destruct tree;reflexivity);
 unfold after_rows;apply build_join;[rewrite <-Q;apply (conjunction_at _ (constant 279) (constant 330) (constant 331))|apply build_join];
 [apply (conjunction_at (input 0) (constant 277) (constant 330) (constant 332))|reflexivity]. Qed.
Lemma fleet_at tree n rest v:build (fleet tree) (n::rest) v=PRAMSourceTape.commands (PRAMFleetDriver.program tree n).
Proof. apply build_join;[apply source_compiles|apply after_at]. Qed.
Definition program tree:=join (join (req tree) (fleet tree)) (result true tree).
Theorem program_at tree n rest v:build (program tree) (n::rest) v=PRAMSourceTape.commands (PRAMGated.program tree n).
Proof. apply build_join;[apply build_join;[apply req_at|apply fleet_at]|reflexivity]. Qed.
