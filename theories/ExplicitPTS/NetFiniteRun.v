From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetExchange NetAdd NetALU NetBatch NetControl NetPropagate NetGates NetCircuit NetCost NetAccess NetVector NetProgram NetBounds NetStore NetInput NetPrecision NetFrameWidth NetScheduleBound.
From PTSrk.ExplicitPTS Require Import Routing SortingNetwork.
From PTSrk.ExplicitPTS Require PRAMProgram PRAMState VectorMachine BatchMemory.
Import ListNotations.

(** Allocate the ports and lanes from the actual commands. The generic
    precision estimate also charges operations in padded lanes and both
    branches. It is conservative for an arbitrary program. *)
Definition max_width cs:=fold_right (fun c m=>Nat.max (PRAMState.width c)m) 1 cs.
Definition used_ports answer cs:=fold_right (fun c m=>Nat.max m(S(Nat.max(PRAMState.left_port c)(Nat.max(PRAMState.right_port c)(PRAMState.destination c))))) (S answer) cs.
Lemma capacity answer cs h: max_width cs<=2^h->
 Forall(fun c=>ports_ok(used_ports answer cs)c /\PRAMState.width c<=2^h)cs /\answer<used_ports answer cs.
Proof. induction cs as [|c tl IH];cbn [used_ports max_width fold_right];intro M;[split;[constructor|lia]|].
 fold (max_width tl) in M;fold (used_ports answer tl);destruct(IH ltac:(lia))as [T A];split;[|lia];constructor.
 - unfold ports_ok,src;split;[split;[intros [];lia|lia]|lia].
 - eapply Forall_impl;[|exact T];intros a [[S0 D] W];split;[split;[intros side;specialize(S0 side);lia|lia]|exact W]. Qed.
Definition stage_precision b c:=expansion(PRAMState.lane_program c)*(S(Nat.max b (Nat.log2_up(S(constants(PRAMState.lane_program c)))))).
Fixpoint precision b cs:=match cs with []=>b|c::tl=>precision(stage_precision b c)tl end.
Lemma grows b c:b<=stage_precision b c. Proof. unfold stage_precision;pose proof(positive_expansion(PRAMState.lane_program c));nia. Qed.
Lemma complete_width b cs:b<=precision b cs.
Proof. revert b;induction cs;intro v;cbn [precision];[lia|eapply Nat.le_trans;[apply grows|apply IHcs]]. Qed.
Lemma numerical_run h ports cs:Forall(fun c=>ports_ok ports c /\PRAMState.width c<=2^h)cs->
 forall b m,h<b->store_bound b m->Forall PRAMProgram.legal_stage(PRAMState.history cs m)->
 valid_schedule ports h (precision b cs)m cs.
Proof. induction 1 as [|c tl [[Ports Dest] Width] F IH];intros b m H M Hist;cbn [valid_schedule precision];[exact I|].
 destruct(history_good c tl m Hist)as [Legal Rest];set(p:=PRAMState.lane_program c);set(base:=S(Nat.max b (Nat.log2_up(S(constants p))))).
 assert (B:b<=base) by (unfold base;lia).
 assert (CB:constants p<2^base).
 { assert(S(constants p)<=2^Nat.log2_up(S(constants p))) by (apply Nat.log2_up_le_pow2;lia).
   assert(2^Nat.log2_up(S(constants p))<=2^base) by (apply Nat.pow_le_mono_r;unfold base;lia);lia. }
 assert (Ms:store_bound base m) by (eapply store_widen;[exact B|exact M]).
 assert (At:forall i,i<2^h->program_width(stage_precision b c)(PRAMState.incoming m c)i PRAMProgram.initialized p).
 { intros i D;unfold stage_precision;fold p base;apply program_bound;auto using initialized_small,memory_bound;
   [lia|assert(2^h<=2^base) by (apply Nat.pow_le_mono_r;lia);lia]. }
 pose proof(grows b c)as Up.
 assert(Next:store_bound(stage_precision b c)(PRAMState.transition c m)).
 { apply transition_bound;[now apply store_widen with(b:=b)|intros i I;apply At;lia]. }
 split;[unfold valid_command;split;[exact Ports|split;[exact Dest|split;[exact Width|split;[intros i I;eapply prog_weaken;[apply complete_width|apply At;exact I]|exact Legal]]]]|apply IH;[lia|exact Next|exact Rest]]. Qed.
Definition represented {h}(ports:nat)(f:file h):PRAMState.store:=fun p i=>
 if p<?ports then VectorMachine.lookup (bmap number(rows f p))(number(fallback f p))i else 0.
Lemma own_file h ports (f:file h):describes ports f(represented ports f).
Proof. intros p I i;unfold represented;now rewrite (proj2(Nat.ltb_lt _ _) I). Qed.
Lemma own_bound h ports (f:file h) b:narrow ports b f->store_bound b(represented ports f).
Proof. intros N p i;unfold represented;destruct(Nat.ltb_spec0 p ports)as [P|P];[|pose proof(Nat.pow_nonzero 2 b ltac:(lia));lia].
 destruct(N p P)as [X Y];unfold VectorMachine.lookup,BatchMemory.fetch;destruct(Nat.ltb_spec0 i (2^h))as [D|D].
 - rewrite bmap_read; specialize(X i D);eapply Nat.lt_le_trans;[apply word_range|apply Nat.pow_le_mono_r;lia].
 - eapply Nat.lt_le_trans;[apply word_range|apply Nat.pow_le_mono_r;lia]. Qed.
Definition complete_code ports w cs answer:=Seq(schedule ports w cs)(Seq(port_data answer)(Op FirstInput)).
Lemma code_wiring n h size len p u :p<n->u<=1+500*size+26*(n+5)^2*len->
  6+2*p+u<=500*size+30*(n+5)^2*(len+1)+20*(h+1).
Proof. intros P U;replace(len+1)with(S len)by lia;rewrite Nat.mul_succ_r;
 assert(26*(n+5)^2*len<=30*(n+5)^2*len) by (apply Nat.mul_le_mono_r;lia).
 assert(n+5<=(n+5)^2)by(replace((n+5)^2)with((n+5)*(n+5))by (cbn [Nat.pow];rewrite Nat.mul_1_r;reflexivity);rewrite <-(Nat.mul_1_r(n+5)) at 1;apply Nat.mul_le_mono_l;lia);lia. Qed.
Theorem finite_program answer cs h (f:file h) b: let ports:=used_ports answer cs in let m:=represented ports f in let w:=precision b cs in
 h<b->max_width cs<=2^h->narrow ports b f->Forall PRAMProgram.legal_stage(PRAMState.history cs m)->
 exists bs d v,NetCircuit.runs(Begin(complete_code ports w cs answer)(packed ports f))d v(stream bs) /\
 number bs=PRAMState.run cs m answer 0 /\d<=code_bound ports h cs*overhead h (allocated ports h w) /\
 v<=code_bound ports h cs*overhead h (allocated ports h w)*2^h.
Proof. intros ports m w H Width Narrow Hist;destruct(capacity answer cs h Width)as [Size Ans];fold ports in Size,Ans.
 pose proof(complete_width b cs)as Wide;fold w in Wide.
 assert(Small:narrow ports w f)by(intros p I;destruct(Narrow p I)as [B D];split;[intros j J;specialize(B j J);lia|lia]).
 pose proof(numerical_run h ports cs Size b m H (own_bound _ _ _ _ Narrow)Hist)as Good;fold w in Good.
 destruct(schedule_exact ports h w cs ltac:(lia) f m Small (own_file _ _ _) Good)as [out [Run [N Rep]]].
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
Definition file_width {h} (f:file h) ports:=fold_right Nat.max 0
 (map (fun p=>Nat.max (length(fallback f p))
   (fold_right Nat.max 0(map (@length bool)(flatten(rows f p))))) (seq 0 ports)).
Lemma member_bound {A}(fn:A->nat) xs a:In a xs->fn a<=fold_right Nat.max 0(map fn xs).
Proof. induction xs;cbn;[tauto|intros [<-|I];[lia|specialize(IHxs I);lia]]. Qed.
Lemma physically_bounded h (f:file h) ports:narrow ports (file_width f ports) f.
Proof. intros p I;assert(P:In p(seq 0 ports)) by(apply in_seq;lia).
 unfold file_width.
 set (size:=fun p=>Nat.max (length(fallback f p))(fold_right Nat.max 0(map (@length bool)(flatten(rows f p))))).
 pose proof(member_bound size _ _ P)as Limit;fold size;unfold size at 1 in Limit;split;[|lia].
 intros i J;assert(R:In (read(rows f p)i)(flatten(rows f p)))by (rewrite <-(flat_index _ _ [] J);apply nth_In;now rewrite flat_size).
 pose proof(member_bound (@length bool) _ _ R);lia. Qed.
