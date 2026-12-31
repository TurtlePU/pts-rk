From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetKernelBudget NetScheduleBound NetFiniteRun PRAMExpressions PRAMColumns PRAMKernels PRAMControllerBounds
 RequestMachine RequestLayout RequestBatch PRAMProgram PRAMState PRAMFinalGate PRAMRequestWidth.
Import ListNotations.

Lemma request_shape mode n:let cs:=RequestMachine.program mode n in let q:=RequestLayout.lanes mode n in
 Forall (NetKernelBudget.fits (341+RequestMachine.budget mode) q) cs /\source_size cs<=8*RequestMachine.budget mode.
Proof.
 intros cs q;assert (F:Forall (fun k=>fan k<=q) (phases mode n)).
 { unfold phases;rewrite Forall_map,!Forall_app;split;[|split];apply mass. }
 unfold cs;rewrite <-phase_program,<-duration_phases with (n:=n);split;
 [apply (sequence_ports 340 _ q (safe_phases mode n) F)|apply all_sources].
Qed.
Lemma gate_shape mode:let cs:=PRAMFinalGate.program mode in
 Forall (NetKernelBudget.fits (341+PRAMFinalGate.cost mode) 1) cs /\source_size cs<=8*PRAMFinalGate.cost mode.
Proof.
 intro cs;destruct (allowed_gate mode) as [Safe [Fan _]];change (PRAMFinalGate.cost mode) with (duration (gate mode));split;
 [exact (sequence_ports 340 _ 1 Safe Fan)|apply all_sources].
Qed.
