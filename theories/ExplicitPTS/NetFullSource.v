From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing PRAMState PRAMScan NetWords PRAMSourceTape PRAMStencil PRAMCommandStencil NetFrameSource NetForestSource NetRankSource RAMEraseStencil RAMTreeStencil PRAMQuotedVerifier NetPipelineBudget RAMCompactPreparation RAMPreparedTree.
From PTSrk.ExplicitPTS Require PRAMCompactMachine PRAMTreeMachine.
Import ListNotations.
Definition compact words n bits:=join(NetForestSource.pre words Framing.library)(join(NetForestSource.scope_source n)
 (join(NetRankSource.source n(depth n))(RAMEraseStencil.source n(plus(constant 4)bits)(succ n)))).
Lemma compact_at words n bits f v:read f words/4=read f n->build(compact words n bits)f v=commands(RAMCompactPreparation.program(read f words)(read f bits)).
Proof. intro N;unfold compact,RAMCompactPreparation.program;rewrite N;apply build_join;[apply prep_at|apply build_join;[apply NetForestSource.scope_at|apply build_join;[apply NetRankSource.source_at|apply RAMEraseStencil.source_at]]]. Qed.
Definition tree words n bits:=join(RAMTreeStencil.marking(NetFrameSource.source words Framing.claim)words)
 (join(compact(times(constant 4)n)n bits)(RAMTreeStencil.scope n)).
Lemma tree_at words n bits f v:read f words/4=read f n->build(tree words n bits)f v=commands(RAMPreparedTree.program(read f words)(read f bits)).
Proof. intro N;unfold tree,RAMPreparedTree.program;rewrite N;apply build_join;[apply marking_at,NetFrameSource.source_exact|];apply build_join;[apply compact_at;cbn [read];rewrite Nat.mul_comm;apply Nat.div_mul;lia|apply RAMTreeStencil.scope_at]. Qed.
Definition source (mode:bool):=let n:=input 0 in let count:=input 1 in let bits:=input 2 in
 join(if mode then tree count n bits else compact count n bits)(PRAMQuotedVerifier.program mode).
Theorem full_source mode words bits rest wires:build(source mode)(words/4::words::bits::rest)wires=commands(raw mode words bits).
Proof. destruct mode;unfold source,raw,PRAMCompactMachine.program,PRAMTreeMachine.program;apply build_join;
 [apply tree_at;reflexivity|apply PRAMQuotedVerifier.program_at|apply compact_at;reflexivity|apply PRAMQuotedVerifier.program_at]. Qed.
