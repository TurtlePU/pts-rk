From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import PRAMScan PRAMProgram PRAMState MachineRun PRAMTables PRAMMatrix PRAMMatrixFile
 PRAMController PRAMControllerBounds PRAMControllerRun.
Definition width_factor (mode:bool) n:=if mode then 1 else S (Nat.sqrt n).
Theorem controller_dimensions mode n q arena cap fresh steps:q<=5*n+1->arena<=8*(n+1)->cap<=10*(n+1)->fresh<=10*(n+1)->steps<=n->
 let M:=width_limit mode n q arena cap fresh steps in M+1<=48*(n+1)*width_factor mode n /\scan_depth M+2<=10+2*scan_depth (n+1).
Proof.
 intros Q A B C S M;pose proof (power_band n) as [_ Stride];pose proof (Nat.sqrt_spec n) as Sq.
 assert (First:M+1<=48*(n+1)*width_factor mode n) by (unfold M,width_limit,width_factor,row_count;destruct mode;nia).
 split;auto;set (h:=scan_depth (n+1));assert (N:n+1<=2^h) by apply covers.
 assert (F:width_factor mode n<=n+1) by (unfold width_factor;destruct mode;nia).
 assert (Lim:M<=2^(6+(h+h))) by (rewrite !Nat.pow_add_r;change (2^6) with 64;nia).
 apply Nat.log2_le_mono in Lim;rewrite Nat.log2_pow2 in Lim by lia;unfold scan_depth at 1;lia.
Qed.
Theorem controller_rate mode n q arena cap fresh steps:q<=5*n+1->arena<=8*(n+1)->cap<=10*(n+1)->fresh<=10*(n+1)->steps<=n->
 let rate:=controller_fee mode*(10+2*scan_depth (n+1)) in let cs:=execute mode n q arena cap fresh steps in
 effort cs<=48*(n+1)*width_factor mode n*rate /\time cs<=rate.
Proof. intros Q A B C S rate cs;destruct (controller_dimensions mode n q arena cap fresh steps Q A B C S) as [Size Depth];destruct (controller_cost mode n q arena cap fresh steps) as [E T];
 cbv zeta in E,T;fold cs in E,T;split;
 [eapply Nat.le_trans;[exact E|apply Nat.mul_le_mono;[exact Size|unfold rate;apply Nat.mul_le_mono_l,Depth]]|
  eapply Nat.le_trans;[exact T|unfold rate;apply Nat.mul_le_mono_l,Depth]].
Qed.
