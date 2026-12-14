From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetAdd NetALU NetControl NetCircuit NetInput NetPrecision NetFiniteRun NetRawRun NetScheduleBound NetStore NetStage NetProgram NetSearchTemplate.
From PTSrk.ExplicitPTS Require PRAMCompactMachine PRAMState PRAMProgram RecordCodec CompactRecords CompactRefinement TheoremFile.
Import ListNotations.
Lemma command_irrelevant ports w c:command_code ports 0 c=command_code ports w c.
Proof. unfold command_code,run_stage,stage_code;rewrite(program_same w);reflexivity. Qed.
Lemma schedule_irrelevant ports w cs:NetStore.schedule ports 0 cs=NetStore.schedule ports w cs.
Proof. induction cs;cbn [NetStore.schedule];[reflexivity|now rewrite(command_irrelevant ports w),IHcs]. Qed.
Definition checker bits words h:=let cs:=PRAMCompactMachine.program words bits in
 let extra:=Nat.log2_up(max_width cs)-h in application(used_ports 334 cs)h extra 0 cs 334.
Definition compact_verdict ws:=RecordCodec.aligned ws=true /\exists g (F:TheoremFile.file g),
 CompactRecords.represents(RecordCodec.records ws)(CompactRefinement.encode_file F) /\TheoremFile.checked_file F.
Lemma raw_words ws:forall i,input_store ws 0 i=PRAMProgram.array(map number ws)i.
Proof. intro i;unfold input_store,PRAMProgram.array;change(number(nth i ws [])=nth i(map number ws)(number []));now rewrite map_nth. Qed.
Theorem compact_execution bits ws h t:regular h t->words t=map stream ws++repeat Blank (2^h-length ws)->
 Forall(fun xs:list bool=>length xs<=bits)ws->let cs:=PRAMCompactMachine.program(length ws)bits in let extra:=Nat.log2_up(max_width cs)-h in
 let H:=extra+h in let ports:=used_ports 334 cs in let w:=precision(H+input_precision ws+1)cs in
 exists bs d v,NetCircuit.runs(Begin(checker bits (length ws) h)t)d v(stream bs) /\
 (number bs=0 \/number bs=1) /\(number bs=1<->compact_verdict(map number ws)) /\
 d<=rounds_bound ports H w cs /\v<=rounds_bound ports H w cs*2^H.
Proof. intros R E F cs extra H ports w;assert(Fit:Forall(fun x=>x<2^bits)(map number ws)).
 { apply Forall_map;apply Forall_forall;intros x I;pose proof(proj1(Forall_forall _ _)F x I)as L;change(length x<=bits)in L;
   eapply Nat.lt_le_trans;[apply word_range|apply Nat.pow_le_mono_r;lia]. }
 destruct(PRAMCompactMachine.from_words(map number ws)bits(input_store ws) Fit(raw_words ws))as [L [D [Acc _]]].
 rewrite length_map in L,D,Acc;fold cs in L,D,Acc.
 destruct(raw_schedule 334 cs h t ws R E L)as [bs [d [v [Go [Val [Rd Work]]]]]].
 exists bs,d,v;split;[unfold checker,application;fold cs extra H ports;rewrite(schedule_irrelevant ports w cs);exact Go|rewrite Val;split;[exact D|split;[exact Acc|split;assumption]]]. Qed.
