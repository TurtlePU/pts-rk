From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import PRAMState PRAMProgram PRAMExpressions MachineRun PRAMColumns PRAMFleetBanks PRAMFleetDriver
 PRAMNamedVerifier RequestBatch RequestLayout RequestMachine PRAMControllerRate.
Import ListNotations.
Local Opaque PRAMState.run.

Lemma descriptor_total mode n m:let q:=lanes mode n in let cs:=RequestMachine.program mode n in
 below 310 (run cs m) m /\Forall legal_stage (history cs m) /\effort cs<=q*budget mode /\time cs<=budget mode.
Proof.
 intros q cs;set (c:=cols q 310 (slot_fields mode n));set (u:=run c m);
 set (d:=cols q 316 (view_fields n));set (v:=run d u);set (e:=cols q 320 (output_fields n)).
 destruct (publish q 310 310 (slot_fields mode n) 340 m ltac:(lia) ltac:(change (310+6<=340);lia) ltac:(lia) (slot_safe mode n)) as [_ [Ka [La [Wa Ta]]]];fold c u in Ka,La,Wa,Ta.
 destruct (publish q 316 316 (view_fields n) 340 u ltac:(lia) ltac:(change (316+3<=340);lia) ltac:(lia) (view_safe n)) as [_ [Kb [Lb [Wb Tb]]]];fold d v in Kb,Lb,Wb,Tb.
 destruct (publish q 320 320 (output_fields n) 340 v ltac:(lia) ltac:(change (320+8<=340);lia) ltac:(lia) (output_safe n)) as [_ [Kc [Lc [Wc Tc]]]];fold e in Kc,Lc,Wc,Tc.
 assert (Cs:cs=c++d++e) by reflexivity;rewrite Cs,!run_app,!history_app;fold u v;split.
 - intros p P i;rewrite Kc,Kb,Ka by lia;reflexivity.
 - split;[rewrite !Forall_app;exact (conj La (conj Lb Lc))|].
   destruct (append_charge c (d++e)) as [A B];destruct (append_charge d e) as [C D];rewrite A,B,C,D;
   rewrite <-size_uniform with (n:=n);rewrite !Nat.mul_add_distr_l,<-!Nat.add_assoc;
   split;apply Nat.add_le_mono;[exact Wa|apply Nat.add_le_mono;assumption|exact Ta|apply Nat.add_le_mono;assumption].
Qed.
Definition time_bound mode n:=RequestMachine.budget mode+PRAMFleetDriver.cost mode n.
Definition work_bound mode n:=RequestLayout.lanes mode n*RequestMachine.budget mode+48*(n+1)*width_factor mode n*PRAMFleetDriver.cost mode n.
Theorem named_total mode n s:let cs:=PRAMNamedVerifier.program mode n in
 Forall legal_stage (history cs s) /\(run cs s 333 0=0 \/run cs s 333 0=1) /\below 211 (run cs s) s /\
 effort cs<=work_bound mode n /\time cs<=time_bound mode n.
Proof.
 intros cs;set (d:=RequestMachine.program mode n);set (u:=run d s);set (f:=PRAMFleetDriver.program mode n);
 destruct (descriptor_total mode n s) as [K [L [W T]]];fold d u in K,L,W,T;
 destruct (fleet_total mode n u) as [F [B A]];fold f in F,B,A;
 destruct (PRAMFleetDriver.program_cost mode n) as [V Z];fold f in V,Z;
 assert (E:cs=d++f) by reflexivity;rewrite E,history_app,run_app;fold u;split;[apply Forall_app;auto|split;[exact B|split]].
 - intros p P i;rewrite A,K by lia;reflexivity.
 - destruct (append_charge d f) as [WE TE];rewrite WE,TE;split;apply Nat.add_le_mono;assumption.
Qed.
