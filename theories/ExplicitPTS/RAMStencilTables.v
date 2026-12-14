From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits PRAMScan PRAMProgram PRAMState PRAMNames PRAMTables PRAMClosed
 RadixMachine MachineRun MachinePorts BankLayout PRAMNamePorts PRAMScopePorts RAMEraseTables
 PRAMSourceTape PRAMStencil PRAMCommandStencil RAMStencilQuote RAMStencilSort.
Import ListNotations.
Definition reg (p:nat):=constant (relocate p).
Definition lower_layer rest:=let mid:=Var MidReg in let pivot:=Var PivotReg in let key:=Var KeyReg in let lo:=Var LowReg in let hi:=Var HighReg in
 assign MidReg (expr (plusE lo (Half (minusE hi lo)))) (assign PivotReg (expr (ReadAt RightBank mid))
 (branch (expr (eqE pivot key)) (body (Publish Lane mid)) (assign LowReg (expr (Select (ltE pivot key) (plusE mid (Const 1)) lo))
 (assign HighReg (expr (Select (ltE key pivot) mid hi)) rest)))).
Definition probe_body n:=assign KeyReg (expr (ReadAt LeftBank Lane)) (assign LowReg (imm (constant 0))
 (assign HighReg (imm n) (loop (depth n) (body (Publish Lane (Var LowReg))) (lower_layer (slot 0))))).
Lemma probe_body_at n f v:build (probe_body n) f v=program_node (search_program (read f n)).
Proof.
 assert (Loop:build (loop (depth n) (body (Publish Lane (Var LowReg))) (lower_layer (slot 0))) f v=program_node (search_code (scan_depth (read f n)))).
 { apply (build_loop (depth n) (body (Publish Lane (Var LowReg))) (lower_layer (slot 0)) f v (fun j=>program_node (search_code j)));reflexivity. }
 unfold probe_body,search_program;set (lp:=loop (depth n) (body (Publish Lane (Var LowReg))) (lower_layer (slot 0))) in *;clearbody lp;cbn [assign PRAMStencil.tagged tuple fold_right build imm map program_node PRAMSourceTape.tagged chain expr].
 now rewrite Loop.
Qed.
Definition initial_copy n:=template (copy_template n (reg 0) (reg 1)).
Definition probe_copy n:=join (template (copy_template n (reg 1) (reg 1))) (one (cmd n (reg 0) (reg 1) (reg 3) (probe_body n))).
Definition compress_source n w:=join (initial_copy n) (join (sort n (reg 1) (reg 2) w) (probe_copy n)).
Lemma compress_at n w f v:build (compress_source n w) f v=commands (map (rename relocate) (compress (read f n) (read f w))).
Proof.
 unfold compress_source,initial_copy,probe_copy,compress;cbn [map];rewrite map_app,renamed_sort.
 apply (build_join _ _ _ _ [rename relocate (copy (read f n) 0 1)]);[apply emitted|apply build_join];
 [apply sort_at|apply (build_join _ _ _ _ [rename relocate (copy (read f n) 1 1)]);[apply emitted|apply build_one,build_cmd,probe_body_at]].
Qed.
Definition extend_name n w k:=join (compress_source n w) (template (join_template (times k n) n (reg 4) (reg 3) (reg 4))).
Lemma extend_name_at n w k f v:build (extend_name n w k) f v=commands (map (rename relocate) (PRAMNamePorts.extend (read f n) (read f w) (read f k))).
Proof. unfold extend_name,PRAMNamePorts.extend;rewrite map_app;apply build_join;[apply compress_at|apply emitted]. Qed.
Definition pair_template n r:represents (fun f=>[rename relocate (pair_cmd (read f n) (read f r))]).
Proof. unfold represents;quote_commands. Defined.
Definition name_source n w h:=let next:=up n in loop h (extend_name n w (constant 0))
 (join (slot 0) (join (template (pair_template next (input 0))) (extend_name next (times (constant 2) (depth (succ next))) (succ (input 0))))).
Lemma names_at n w h f v:build (name_source n w h) f v=commands (map (rename relocate) (levels (read f n) (read f w) (read f h))).
Proof.
 unfold name_source;apply (build_loop _ _ _ _ _ (fun j=>commands (map (rename relocate) (levels (read f n) (read f w) j))));[apply extend_name_at|intros i].
 cbn [levels];rewrite map_app;apply build_join;[reflexivity|cbn [map];apply (build_join _ _ _ _ [rename relocate (pair_cmd (read f n) i)])].
 - rewrite emitted;cbn [read nth];now rewrite read_up.
 - rewrite extend_name_at;cbn [read nth];rewrite read_up;reflexivity.
Qed.
Definition scope0 n t:represents (fun f=>map (rename relocate) [initial (read f n) (read f t);PRAMScopePorts.extend (read f n) 0]).
Proof. unfold represents;quote_commands. Defined.
Definition scope_next n t i:represents (fun f=>map (rename relocate)
 [advance (read f n) (read f t) (read f i);PRAMScopePorts.extend (read f n) (S(read f i))]).
Proof. unfold represents;quote_commands. Defined.
Definition scope_source n t h:=loop h (template (scope0 n t)) (join (slot 0) (template (scope_next (up n) (up t) (input 0)))).
Lemma scopes_at n t h f v:build (scope_source n t h) f v=commands (map (rename relocate) (PRAMScopePorts.columns (read f n) (read f t) (read f h))).
Proof.
 unfold scope_source;apply (build_loop _ _ _ _ _ (fun j=>commands (map (rename relocate) (PRAMScopePorts.columns (read f n) (read f t) j))));
 [apply emitted|intros i;cbn [PRAMScopePorts.columns];rewrite map_app;apply build_join;[reflexivity|rewrite emitted,!read_up;reflexivity]].
Qed.
Definition before n:represents (fun f=>prepare (read f n)).
Proof. unfold represents;quote_commands. Defined.
Definition source n w t:=join (template (before n)) (join (scope_source n t (depth n)) (name_source n w (depth n))).
Theorem tables_at n w t f v:build (source n w t) f v=commands (tables (read f n) (read f w) (read f t)).
Proof. unfold source,tables,local;rewrite map_app;apply build_join;[apply emitted|apply build_join;[apply scopes_at|apply names_at]]. Qed.
