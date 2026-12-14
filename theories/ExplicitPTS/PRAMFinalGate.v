From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import PRAMState PRAMProgram MachineRun PRAMColumns PRAMExpressions PRAMKernels PRAMMatrix PRAMControllerBounds PRAMDescriptors.
Import ListNotations.

Definition frame (tree:bool):=if tree then 39 else 5.
Definition scope (tree:bool):=if tree then 33 else 58.
Definition gate mode:=[atrow 1 334 (mul (has_tag (frame mode) 1) (mul (has_tag (scope mode) 1) (has_tag 333 1)))].
Definition program mode:=command_list 340 (gate mode).
Definition cost mode:=tariff (gate mode).
Lemma allowed_gate mode:pass 1 (cost mode) (gate mode).
Proof. unfold gate,cost;destruct mode;fixed_pass. Qed.
Lemma binary_eq n:(if n=?1 then 1 else 0)=1 <->n=1.
Proof. destruct (Nat.eqb_spec n 1);intuition discriminate. Qed.
Theorem decides mode s:let cs:=program mode in let v:=run cs s 334 0 in
 Forall legal_stage (history cs s) /\(v=0 \/v=1) /\
 (v=1 <-> s (frame mode) 0=1 /\s (scope mode) 0=1 /\s 333 0=1) /\
 effort cs<=cost mode /\time cs<=cost mode.
Proof.
 intros cs v;destruct (allowed_gate mode) as [Safe [Mass _]];
 destruct (kernels_run 340 (gate mode) s s Safe ltac:(intros p P i;reflexivity)) as [L A];fold cs in L,A;
 destruct (kernel_bounds 340 1 (gate mode) Mass) as [W T];fold cs in W,T;
 assert (D:duration (gate mode)=cost mode) by reflexivity;rewrite D in W,T;rewrite Nat.mul_1_l in W;
 assert (Val:v=Nat.b2n (s (frame mode) 0=?1)*(Nat.b2n (s (scope mode) 0=?1)*Nat.b2n (s 333 0=?1))).
 { unfold v;rewrite A by lia;unfold gate;cbn [semantics];rewrite at_self by lia;reflexivity. }
 rewrite Val;destruct (Nat.eqb_spec (s (frame mode) 0) 1), (Nat.eqb_spec (s (scope mode) 0) 1), (Nat.eqb_spec (s 333 0) 1);
 cbn [Nat.b2n Nat.mul Nat.add];intuition congruence.
Qed.
