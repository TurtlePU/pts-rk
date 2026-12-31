From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits Framing RecordCodec PRAMScan PRAMProgram PRAMState PRAMRows PRAMNames
 RAMErasePacking RAMEraseScan RAMErasePointers RAMEraseGather RAMEraseColumns RAMEraseProgram RAMEraseArena RAMEraseDriver
 GroupMachine RadixMachine RangeMachine BankLayout MachinePorts PRAMSourceTape PRAMStencil PRAMCommandStencil RAMStencilQuote RAMStencilSort.
Import ListNotations.
Definition reg i:=constant (RAMEraseArena.port i).
Definition cap n:=power (depth n).
Definition lanes n:=succ (times (constant 2) (cap n)).
Definition short xs k:=match k with 6|7|8|11|12|19=>[]|_=>recipe xs k end.

Ltac normalized_quotes:=
 lazymatch goal with |-build ?a ?f ?v=PRAMSourceTape.commands ?xs=>
 let raw:=eval cbv beta iota zeta delta [short recipe map padding RAMEraseScan.width_cmd original_cmd
 boundary_command safe_cmd acc_cmd diff_cmd extent_cmd addr_cmd record_cmd reorder select_cmd lanes_out capacity rounds sample
 field_port field_src RAMEraseArena.columns fields raw_cmd collect RAMEraseArena.finish stride] in xs in
 change (build a f v=PRAMSourceTape.commands raw);repeat rewrite repeat_length;
 lazymatch goal with |-build ?a f v=PRAMSourceTape.commands ?rows=>let t:=quote_list f rows in unify a t;reflexivity end end.
Definition short_template k n:represents (fun f=>map (rename RAMEraseArena.port) (short (sample (read f n)) k)).
Proof.
 do 30 (destruct k as [|k];[unfold represents;unshelve eexists;[shelve|];intros f v;normalized_quotes|]);exists (fixed Nil);reflexivity.
Defined.

Definition group_seed n:represents (fun f=>[GroupMachine.tag_bank (read f n) (RAMEraseArena.port 5) (RAMEraseArena.port 6)]).
Proof. unfold represents;quote_commands. Defined.
Definition group_source n:=join (template (group_seed (cap n))) (sort (cap n) (reg 6) (reg 30) (plus (depth n) (depth n))).
Lemma group_at n f v:build (group_source n) f v=PRAMSourceTape.commands (map (rename RAMEraseArena.port) (recipe (sample (read f n)) 6)).
Proof.
 unfold group_source;cbn [recipe construct map];rewrite renamed_sort;unfold capacity,rounds,sample;rewrite repeat_length;
 apply (build_join _ _ _ _ [GroupMachine.tag_bank (2^scan_depth(read f n)) (RAMEraseArena.port 5) (RAMEraseArena.port 6)]);
 [apply emitted|apply sort_at].
Qed.
Definition halves n:=loop n (expr (ReadAt LeftBank Lane)) (PRAMCommandStencil.half (slot 0)).
Lemma halves_at n f v:build (halves n) f v=expr_node (quotient (read f n) (ReadAt LeftBank Lane)).
Proof. unfold halves;apply (build_loop _ _ _ _ _ (fun j=>expr_node (quotient j (ReadAt LeftBank Lane))));reflexivity. Qed.
Definition original_source n:=one (cmd (cap n) (reg 6) (reg 6) (reg 7) (publish lane
 (calc Minus (expr (ReadAt LeftBank Lane)) (calc Times (imm (cap n)) (halves (depth n)))))).
Lemma original_at n f v:build (original_source n) f v=PRAMSourceTape.commands (map (rename RAMEraseArena.port) (recipe (sample (read f n)) 7)).
Proof.
 unfold original_source;cbn [recipe map];unfold rounds,sample;rewrite repeat_length;apply build_one,build_cmd.
 pose proof (halves_at (depth n) f v) as H;set (s:=halves (depth n)) in *;clearbody s.
 cbn [publish calc imm lane expr PRAMStencil.tagged tuple fold_right build];rewrite H;reflexivity.
Qed.
Definition scan_seed n:represents (fun f=>[rename RAMEraseArena.port (width_cmd (sample (read f n)) 7 0 8)]).
Proof. unfold represents;unshelve eexists;[shelve|];intros f v;normalized_quotes. Defined.
Definition scan_source n:=join (template (scan_seed n)) (PRAMCommandStencil.scan (cap n) (reg 8) (depth (cap n))).
Lemma scan_at n f v:build (scan_source n) f v=PRAMSourceTape.commands (map (rename RAMEraseArena.port) (recipe (sample (read f n)) 8)).
Proof.
 unfold scan_source;cbn [recipe map];rewrite renamed_scan;apply (build_join _ _ _ _ [rename RAMEraseArena.port (width_cmd (sample (read f n)) 7 0 8)]);
 [apply emitted|unfold capacity,rounds,sample;rewrite repeat_length;apply PRAMCommandStencil.scan_at].
Qed.
Definition gather_source n:=one (cmd (lanes n) (reg 8) (reg 8) (reg 19)
 (assign KeyReg (expr (plusE Lane (Const 1))) (assign LowReg (expr (Const 0))
  (assign HighReg (imm (cap n)) (PRAMCommandStencil.search (succ (depth n))))))).
Lemma gather_at n f v:build (gather_source n) f v=PRAMSourceTape.commands (map (rename RAMEraseArena.port) (recipe (sample (read f n)) 19)).
Proof.
 unfold gather_source;cbn [recipe map];unfold gather_slot,lanes_out,capacity,rounds,sample;rewrite repeat_length;
 apply build_one,build_cmd;pose proof (PRAMCommandStencil.search_at (succ (depth n)) f v) as H;
 set (s:=PRAMCommandStencil.search (succ (depth n))) in *;clearbody s;
 cbn [assign imm expr PRAMStencil.tagged tuple fold_right build];rewrite H;reflexivity.
Qed.
Definition bounds_source n p d:=one (PRAMCommandStencil.bounds n (cap n) (succ (depth n)) (reg p) (reg 6) (reg d)).
Definition stage n k:=match k with 6=>group_source n|7=>original_source n|8=>scan_source n
 |11=>bounds_source n 9 11|12=>bounds_source n 10 12|19=>gather_source n|_=>template (short_template k n) end.
Lemma stage_at n k f v:build (stage n k) f v=PRAMSourceTape.commands (map (rename RAMEraseArena.port) (recipe (sample (read f n)) k)).
Proof.
 do 30 (destruct k as [|k];[first [apply group_at|apply original_at|apply scan_at|apply gather_at|apply emitted|
   (cbn [stage recipe map];unfold bounds_source,capacity,rounds,sample;rewrite repeat_length;apply build_one,PRAMCommandStencil.bounds_at)]|]).
 apply emitted.
Qed.
