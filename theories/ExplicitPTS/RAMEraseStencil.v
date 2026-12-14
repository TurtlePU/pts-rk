From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits RecordCodec PRAMScan PRAMProgram PRAMState
 RAMEraseProgram RAMErasePacking RAMEraseArena RAMEraseTables RAMEraseDriver
 MachinePorts PRAMSourceTape PRAMStencil PRAMCommandStencil RAMStencilQuote RAMStencilPackets RAMStencilTables.
Import ListNotations.
Fixpoint stages n ks:=match ks with
 |[]=>PRAMCommandStencil.empty|k::tl=>join (RAMStencilPackets.stage n k) (stages n tl) end.
Lemma stages_at n ks f v:build (stages n ks) f v=commands (map (rename RAMEraseArena.port) (flat_map (recipe (sample (read f n))) ks)).
Proof. induction ks;[reflexivity|cbn [stages flat_map];rewrite map_app;apply build_join;[apply stage_at|apply IHks]]. Qed.
Definition last_columns n:represents (fun f=>RAMEraseArena.columns (sample (read f n))).
Proof.
 unfold represents;unshelve eexists;[shelve|];intros f v;normalized_quotes.
Defined.
Definition source n w top:=let k:=plus (succ n) (RAMStencilPackets.lanes n) in
 join (join (stages n (seq 5 25)) (template (last_columns n))) (RAMStencilTables.source k w top).
Theorem source_at n w top f v:build (source n w top) f v=commands (RAMEraseDriver.driver (read f n) (read f w) (read f top)).
Proof. unfold source,RAMEraseDriver.driver,RAMEraseArena.program;apply build_join;[apply build_join;[apply stages_at|apply emitted]|
 apply tables_at]. Qed.
