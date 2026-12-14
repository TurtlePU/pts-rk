From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import RAMPortGraph RAMPortTrace.
From PTSrk.ExplicitPTS.research Require Import RadixPartition RadixLevelDriver.
From PTSrk.ExplicitPTS.research Require RadixLevelHost RadixLevelStep RadixRankBits RadixRankPorts RadixScatterNext.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Local Abbreviation sym:=RadixLevelHost.symbol.
Local Abbreviation pos:=RadixLevelHost.positive.
Local Abbreviation rules:=RadixLevelHost.table.
Local Abbreviation bank:=(RadixRankBits.bank(list bool)).
Definition bounded k l b:= home b<=l /\ length(requests b)<=k /\ leaves(queries b)<=2*k /\ height(queries b)<=l+1.
Ltac order_expression := first [assumption|apply Nat.le_refl|apply Nat.add_le_mono;order_expression|
 apply Nat.mul_le_mono;order_expression|apply le_n_S;order_expression].
Lemma rounds_mono a c f h t A C F H T:a<=A->c<=C->f<=F->h<=H->t<=T ->
 RadixLevelStep.rounds a c f h t<=RadixLevelStep.rounds A C F H T.
Proof. intros;unfold RadixLevelStep.rounds,RadixLevelStep.gather_rounds;cbn zeta;order_expression. Qed.
Lemma work_mono a c f h k n A C F H K N:a<=A->c<=C->f<=F->h<=H->k<=K->n<=N ->
 RadixLevelStep.work a c f h k n<=RadixLevelStep.work A C F H K N.
Proof. intros;unfold RadixLevelStep.work,RadixLevelStep.gather_work;cbn zeta;order_expression. Qed.
Lemma allowance aw f k l t b:aw<=l->f<=l->bounded k l b->RadixRankPorts.leaves t<=k->
 RadixRankPorts.height t<=3*l+1->
 stage_rounds aw f t b<=1000*(l+2)^2 /\ stage_work aw f t b<=1000*(k+1)*(l+2).
Proof.
 intros A F [H [K [Q HQ]]] T HT. destruct (shape_raw t (queries b))as [S L].
 change (height(packet_bank t b)=Datatypes.S(Nat.max (RadixRankPorts.height t)(height(queries b)))) in S.
 change (leaves(packet_bank t b)=RadixRankPorts.leaves t+leaves(queries b)) in L;unfold stage_rounds,stage_work.
 assert (M:Nat.max (RadixRankPorts.height t)(height(queries b))<=3*l+1)by lia.
 assert (RawH: height(packet_bank t b)<=3*l+2)by lia.
 assert (RawK: leaves(packet_bank t b)<=3*k)by lia.
 split.
 - transitivity(5+(3*(3*l+1)+2*l+2*l+8)+RadixLevelStep.rounds l l l l (3*l+2)).
   + apply Nat.add_le_mono;[order_expression|apply rounds_mono;assumption].
   + unfold RadixLevelStep.rounds,RadixLevelStep.gather_rounds;clear -l;cbn zeta;rewrite Nat.pow_2_r;nia.
 - transitivity(5+((2*l+2*l+8)*k+(2*l+6)*(2*k))+RadixLevelStep.work l l l l (3*k) k).
   + apply Nat.add_le_mono;[order_expression|apply work_mono;assumption].
   + unfold RadixLevelStep.work,RadixLevelStep.gather_work;clear -l k;cbn zeta;nia.
Qed.
Section Driver.
Variables aw f:nat.
(** The history lists the actual banks returned by the machine. The next
    request reads the preceding bank. The last bank and all archived banks
    are together at the return port, including on an empty schedule. *)
Inductive history:bank->list batch->list bank->bank->Prop:=
 |done t:history t [] [] t
 |cons t b u bs hs final:
   RadixRankBits.result u=mathematical aw f t b->history u bs hs final->
   history t (b::bs)(t::hs) final.
Fixpoint stack {A:Set} ts(acc:term sym A):=match ts with
 |[]=>acc|t::tl=>stack tl(keep t acc) end.
Theorem run {A:Set} bs k l t acc(o:term sym A):
 aw<=l->f<=l->Forall(fun b=>good aw f b /\ bounded k l b)bs->
 RadixScatterNext.address_width t aw->RadixRankBits.width t f->
 RadixRankPorts.leaves t<=k->RadixRankPorts.height t<=3*l+1->
 exists final hs d v,RAMPortTrace.path pos rules (start aw f t bs acc o)d v(exit_ final(stack hs acc)o) /\
 history t bs hs final /\ RadixScatterNext.address_width final aw /\ RadixRankBits.width final f /\
 d<=2+length bs*(1000*(l+2)^2) /\ v<=2+length bs*(1000*(k+1)*(l+2)).
Proof.
 intros A0 F Batches;revert t acc;induction Batches as [|b bs [G Bound] Rest IH];intros t acc Addr Width K H.
 - exists t,[],2,2;split;[apply stopping|];split;[constructor|split;[exact Addr|split;[exact Width|cbn;lia]]].
 - destruct (@one_level aw f A t b bs acc o G Addr Width)as [u [d [v [Go [Names [AU [WU [KU [HU [D V]]]]]]]]]].
   destruct (@allowance aw f k l t b A0 F Bound K H)as [RD WV].
   destruct Bound as [Home [Size [QS QH]]].
   destruct (IH u (keep t acc) AU WU ltac:(eapply Nat.le_trans;[apply Nat.eq_le_incl;exact KU|exact Size]) ltac:(eapply Nat.le_trans;[exact HU|lia]))as [final [hs [e [z [End [Hist [AF [WF [E Z]]]]]]]]].
   exists final,(t::hs),(d+e),(v+z);split.
   + eapply RAMPortTrace.link;[exact Go|exact End].
   + split;[econstructor;eassumption|]. split;[exact AF|split;[exact WF|]]. cbn [length Nat.mul];split;lia.
Qed.
End Driver.
Print Assumptions run.
