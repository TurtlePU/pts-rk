From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits PRAMScan PRAMProgram PRAMState PRAMNames PRAMTables
 RadixMachine MachineRun MachinePorts BankLayout PRAMNamePorts PRAMSourceTape PRAMStencil PRAMCommandStencil RAMStencilQuote.
Import ListNotations.

Definition flags_template n p q r:represents (fun f=>[flags (read f n) (read f p) (read f q) (read f r)]).
Proof. unfold represents;quote_commands. Defined.
Definition scatter_template n p q r:represents (fun f=>[scatter (read f n) (read f p) (read f q) (read f r)]).
Proof. unfold represents;quote_commands. Defined.
Definition partition n p q r:=join (template (flags_template n p q r))
 (join (PRAMCommandStencil.scan n q (depth n)) (template (scatter_template n p q r))).
Lemma partition_at n p q r f v:build (partition n p q r) f v=commands (partition_pass (read f n) (read f p) (read f q) (read f r)).
Proof.
 unfold partition,partition_pass;apply (build_join _ _ _ _ [flags (read f n) (read f p) (read f q) (read f r)]
   (scan_commands (read f n) (read f q) (scan_depth (read f n))++[scatter (read f n) (read f p) (read f q) (read f r)]));
 [apply emitted|apply build_join;[apply (scan_at n q (depth n) f v)|apply emitted]].
Qed.
Definition sort n p q count:=loop count PRAMCommandStencil.empty (join (slot 0) (partition (up n) (up p) (up q) (input 0))).
Lemma sort_at n p q count f v:build (sort n p q count) f v=commands (sorting (read f n) (read f p) (read f q) (read f count)).
Proof.
 unfold sort;apply (build_loop _ _ _ _ _ (fun j=>commands (sorting (read f n) (read f p) (read f q) j)));[reflexivity|intros i].
 cbn [sorting];apply build_join;[reflexivity|rewrite partition_at,!read_up;reflexivity].
Qed.
Lemma renamed_scan ren n p h:map (rename ren) (scan_commands n p h)=scan_commands n (ren p) h.
Proof. induction h;[reflexivity|cbn [scan_commands];rewrite map_app,IHh;reflexivity]. Qed.
Lemma renamed_sort ren n p q h:map (rename ren) (sorting n p q h)=sorting n (ren p) (ren q) h.
Proof. induction h;[reflexivity|cbn [sorting];rewrite map_app,IHh;unfold partition_pass;cbn [map];rewrite map_app,renamed_scan;reflexivity]. Qed.
Definition join_template a b p q d:represents (fun f=>[concatenate (read f a) (read f b) (read f p) 0 (read f q) 0 (read f d)]).
Proof. unfold represents;quote_commands. Defined.
Definition copy_template n p q:represents (fun f=>[copy (read f n) (read f p) (read f q)]).
Proof. unfold represents;quote_commands. Defined.
