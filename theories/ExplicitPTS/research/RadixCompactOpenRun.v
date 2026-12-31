From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetAdd NetVector PRAMPortData RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection PRAMPortSignature.
From PTSrk.ExplicitPTS.research Require RadixCompactIntake RadixCompactInlet RadixCompactHandoffRun RadixCompactBanks.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Module M:=RadixCompactMachine.
Module H:=RadixCompactHandoffPorts.
Section OpenRun.
Variable b:nat.
Local Abbreviation T:=(@M.label b).
Local Abbreviation back:=(@M.back b).
Local Abbreviation phase:=(@M.phase b).
Local Abbreviation jobs:=(@M.jobs b).
Local Abbreviation s:=(@RadixCompactHandoffRun.s T unit phase).
Local Abbreviation pos:=(@M.pos b).
Local Abbreviation aux:=(@M.aux b).
Local Abbreviation tab:=(@M.table b).
Definition heap d:=rename back(@RadixCompactInlet.heap b d).
Definition reg q lib m rs rr bank i:=rename back(@RadixCompactVerdictGround.socket b q lib m rs rr bank i).
Definition boundary q lib m rs rr bank:=let saved:=reg q lib m rs rr bank in s H.Finish[saved 4;saved 5;saved 6].
Definition socket q lib x bank m0 rs0 rr0 db rs:=let k:=3+NetBits.width(S b)q in let f:=2+k in
 s H.Enter[s H.Ordinary[heap db;heap(RadixOrdinaryDirectory.database k x lib);heap(RadixPositionTable.position_db f rs(RadixOrdinaryNames.trees lib x))];
 heap(RadixPoolDirectory.store_for k lib);heap(RadixPositionTable.origin_db k lib);heap(RadixPositionTable.position_db f rs0(RadixJointBounds.forest lib));
 s H.JobNil[];s H.WordNil[];boundary q lib m0 rs0 rr0 bank].
Lemma physical_store d:heap d=rename jobs(rename RadixCompactHost.native(@RadixRAMTrie.store unit d)).
Proof. unfold heap,RadixCompactInlet.heap;rewrite !rename_twice;apply RadixCompactEntryFields.store_agrees;intros x P.
 change(back(RadixCompactCommon.parent b(RadixCompactCommon.Memory x))=jobs(RadixCompactBase.pin(RadixCompactCommon.Memory x))).
 unfold M.back,M.jobs,M.engine,M.release;now rewrite @RadixCompactBase.shared by exact P. Qed.
Definition garbage t:=rename back(@RadixCompactInlet.liftfield b t).
Lemma positive t:RadixPositiveErase.owned RadixOrdinaryRawHost.pos RadixOrdinaryRawHost.aux 10 t=true->
 RadixPositiveErase.owned pos aux 10(garbage t)=true.
Proof. unfold garbage,RadixCompactInlet.liftfield;rewrite rename_twice;apply RadixStoreErase.lift;
 [apply RadixCompactInlet.ordinary_sign|apply RadixCompactInlet.ordinary_degree]. Qed.
Lemma positive_reg q lib m rs rr t:RadixPositiveErase.owned pos aux 10(reg q lib m rs rr t 0)=true.
Proof. apply(@RadixStoreErase.lift _ _ _ back _ pos _ aux 10 _ (fun _=>eq_refl)(fun _=>eq_refl));apply RadixCompactInlet.mark. Qed.
Lemma word_bank t:rename back(@RadixCompactInlet.bits b t)=@RadixCompactHandoffRun.bank T unit(@M.movement b)RadixRAMTreeRecode.Input t.
Proof. unfold RadixCompactInlet.bits,RadixCompactHandoffRun.bank;induction t;cbn [datum rename map];rewrite ?IHt,?IHt1,?IHt2,?IHt3;reflexivity. Qed.
Lemma phase_pos x:pos(phase x)=H.pos x.
Proof. apply RadixCompactHandoffHost.phase_pos,M.polarity. Qed.
Lemma move_pos x:pos(@M.movement b x)=RadixRAMTreeRecode.pos x.
Proof. apply RadixCompactRecodeHost.pol;[apply RadixCompactBase.src_pos|apply RadixCompactBase.dst_pos]. Qed.
Lemma spent a c d e mark:
 agents mark=1->RadixCompactHandoffRun.heap[garbage a;garbage c;garbage d;garbage e;mark]=
 fold_right Nat.add 0(map agents[a;c;d;e])+1.
Proof. intro One;unfold RadixCompactHandoffRun.heap,garbage,RadixCompactInlet.liftfield;cbn[fold_right map];rewrite !count_ports,One;lia. Qed.
Theorem prepared ws lib a t m rs rr db next m0 rs0 rr0:let q:=length ws in let w:=NetBits.width(S b)q in let k:=3+w in
 let g:=RadixCompactEntryFields.bank k a lib t m rs rr db next in let o:=RadixCompactBanks.socket b q lib m0 rs0 rr0 t in
 Forall(fun x:list bool=>length x=w)ws->regular(Nat.log2_up q)t->NetWords.words t=map NetBits.stream ws++repeat Blank(2^Nat.log2_up q-q)->
 exists d,RadixBackendWire.path pos tab(place(@M.width b)(@RadixCompactWidth.result b unit k a lib t m rs rr db next o))d d
 (@RadixCompactIntake.inlet b unit t(socket q lib a t m0 rs0 rr0 db rs)) /\ d<=25*(q+1)*(w+1)+2*size g+6.
Proof. intros q w k g o W R Cells;set(L:=RadixCompactEntryFields.l g);set(Rt:=RadixCompactEntryFields.r g);set(st:=reg q lib m0 rs0 rr0 t).
 pose proof(@RadixCompactEntryFields.leaves k a lib t m rs rr db next)as All.
 change(forallb(RadixPositiveErase.owned RadixOrdinaryRawHost.pos RadixOrdinaryRawHost.aux 10)[L 0;L 1;Rt 3;Rt 4]=true)in All;
 cbn[forallb]in All;rewrite !andb_true_iff in All;destruct All as[A0[B0[C0[D0 _]]]].
 assert(Safe:RadixCompactHandoffRun.clean pos aux[garbage(L 0);garbage(L 1);garbage(Rt 3);garbage(Rt 4);st 0]).
 { unfold RadixCompactHandoffRun.clean;cbn[forallb];rewrite !andb_true_iff;repeat first[split|reflexivity|apply positive;assumption|apply positive_reg]. }
 set(O:=RadixOrdinaryDirectory.database k a lib);set(Z:=RadixPositionTable.position_db (2+k) rs(RadixOrdinaryNames.trees lib a)).
 destruct(@RadixCompactHandoffRun.launch T unit phase pos aux tab phase_pos (@M.handoff b)
 (@RadixCompactHandoffHost.collect _ _ _ _ _ _) (@RadixCompactHandoffHost.restart _ _ _ _ _ _)
 (@M.movement b)move_pos(@M.recode_hit b)eq_refl eq_refl w ws t(garbage(L 0))(garbage(L 1))(heap db)(heap O)(heap Z)(garbage(Rt 3))(garbage(Rt 4))(st 0)(st 1)(st 2)(st 3)(st 4)(st 5)(st 6) W R Cells Safe)as[d[Run Cost]].
 exists d;split.
 - pose proof(f_equal(place back)(@RadixCompactInlet.attached b q lib a t m rs rr db next m0 rs0 rr0))as Start;
   rewrite place_twice in Start;let rhs:=match type of Start with _ = ?rhs=>constr:(rhs)end in change(place(@M.width b)(@RadixCompactWidth.result b unit k a lib t m rs rr db next o)=rhs)in Start;
   rewrite Start;cbn[place rename map seq];rewrite word_bank;unfold RadixCompactIntake.inlet,socket,boundary;
   unfold st,reg in Run;rewrite RadixCompactInlet.origins,RadixCompactInlet.positions,RadixCompactInlet.pool in Run|-*;exact Run.
 - assert(Mark:agents(st 0)=1)by(unfold st,reg;rewrite count_ports;apply RadixCompactInlet.mark).
   rewrite spent in Cost by exact Mark;pose proof(@RadixCompactEntryFields.field_sum k a lib t m rs rr db next)as Limit;
   change(fold_right Nat.add 0(map agents[L 0;L 1;Rt 3;Rt 4])<=size g)in Limit;lia. Qed.
End OpenRun.
Print Assumptions prepared.
