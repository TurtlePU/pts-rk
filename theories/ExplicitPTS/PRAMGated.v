From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import PRAMState PRAMProgram PRAMExpressions MachineRun PRAMNamedVerifier PRAMNamedBanks PRAMFinalGate.
Import ListNotations.
Local Opaque PRAMState.run.

Definition program mode n:=PRAMNamedVerifier.program mode n++PRAMFinalGate.program mode.
Definition work_bound mode n:=PRAMNamedBanks.work_bound mode n+PRAMFinalGate.cost mode.
Definition time_bound mode n:=PRAMNamedBanks.time_bound mode n+PRAMFinalGate.cost mode.
Theorem gated mode n s:let cs:=program mode n in let t:=run cs s 334 0 in
 Forall legal_stage (history cs s) /\(t=0 \/t=1) /\
 (t=1<->s (frame mode) 0=1 /\s (scope mode) 0=1 /\run (PRAMNamedVerifier.program mode n) s 333 0=1) /\
 effort cs<=work_bound mode n /\time cs<=time_bound mode n.
Proof.
 intros cs t;set (a:=PRAMNamedVerifier.program mode n);set (u:=run a s);set (b:=PRAMFinalGate.program mode);
 destruct (named_total mode n s) as [L [Bit [K [W D]]]];fold a u in L,Bit,K,W,D;
 destruct (decides mode u) as [L' [B [E [W' D']]]];fold b in L',B,E,W',D';
 assert (C:cs=a++b) by reflexivity;unfold t;rewrite C,run_app,history_app;fold u;
 split;[apply Forall_app;auto|split;[exact B|split]].
 - rewrite E;rewrite !K by (destruct mode;cbv [frame scope];lia);reflexivity.
 - destruct (append_charge a b) as [X Y];rewrite X,Y;split;apply Nat.add_le_mono;assumption.
Qed.
