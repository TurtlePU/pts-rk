From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetAdd NetPropagate NetControl NetCircuit NetCost NetEnv NetBounds NetStore NetInput NetPrecision NetFiniteRun NetScheduleBound.
From PTSrk.ExplicitPTS Require Import Routing SortingNetwork.
From PTSrk.ExplicitPTS Require PRAMState VectorMachine BatchMemory.
Lemma measured_file ports h w cs answer (f:file h) m:answer<ports->h<w->narrow ports w f->describes ports f m->valid_schedule ports h w m cs->
 exists bs d v,NetCircuit.runs(Begin(complete_code ports w cs answer)(packed ports f))d v(stream bs) /\
 number bs=PRAMState.run cs m answer 0 /\d<=code_bound ports h cs*overhead h (allocated ports h w) /\
 v<=code_bound ports h cs*overhead h (allocated ports h w)*2^h.
Proof. intros Ans Hw Small Init Good.
 destruct(schedule_exact ports h w cs Hw f m Small Init Good)as [out [Run [N Rep]]].
 set(bits:=read(rows out answer)0). destruct(N answer Ans)as [Data _].
 assert(Head:executes h (allocated ports h w)(complete_code ports w cs answer)(packed ports f)(stream bits)).
 { unfold complete_code;eapply credit_seq;[exact Run|eapply credit_seq;[now apply peek_data|apply head_bank;intros i I;pose proof(allocated_wide ports h w);specialize(Data i I);lia]]. }
 destruct Head as [d [v [Pr [D V]]]];exists bits,d,v;split;[exact Pr|].
 specialize(Rep answer Ans 0);unfold VectorMachine.lookup,BatchMemory.fetch in Rep.
 assert(Pow:0<2^h)by(pose proof(Nat.pow_nonzero 2 h ltac:(lia));lia).
 rewrite (proj2(Nat.ltb_lt _ _) Pow),bmap_read in Rep;split;[exact Rep|].
 pose proof(schedule_cost _ _ _ _ _ Good)as U;destruct(unit_budget h(allocated ports h w))as [Sp Wk].
 assert(K:instructions(complete_code ports w cs answer)<=code_bound ports h cs).
 { unfold complete_code,code_bound,port_data;cbn [instructions];rewrite projection_cost;eapply Nat.le_trans;[|apply code_wiring;[exact Ans|exact U]];lia. }
 split;[eapply Nat.le_trans;[exact D|apply Nat.mul_le_mono;assumption]|rewrite <-Nat.mul_assoc;eapply Nat.le_trans;[exact V|apply Nat.mul_le_mono;assumption]]. Qed.
