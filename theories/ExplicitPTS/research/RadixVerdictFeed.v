From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection RAMPortGraft Serial.
From PTSrk.ExplicitPTS.research Require Import RadixPartition.
From PTSrk.ExplicitPTS.research Require RadixVerdictExecute RadixVerdictAdapter RadixVerdictWire RadixVerdictJoin RadixVerdictRows RadixCatalogCost RadixCatalogRun RadixCatalogVerdict RadixScatterNextInputs RadixChoicePorts RadixRAMTrie RadixMasterHeader.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Section Actual.
Variable b:nat.
Local Abbreviation i:=(@RadixVerdictExecute.wire b).
Local Abbreviation k:=(@RadixVerdictExecute.native b).
Local Abbreviation label:=(RadixVerdictExecute.label b).
Lemma raw_word {X:Set}bs:rename i(@RadixVerdictWire.raw X bs)=rename(@RadixVerdictExecute.memory b)(RadixRAMTrie.word bs).
Proof. induction bs;[reflexivity|change(@node label X(RadixVerdictExecute.memory b(RadixRAMTrie.hd(NetWords.Digit a)))[rename i(RadixVerdictWire.raw bs)]=node(RadixVerdictExecute.memory b(RadixRAMTrie.hd(NetWords.Digit a)))[rename(@RadixVerdictExecute.memory b)(RadixRAMTrie.word bs)]);now rewrite IHbs]. Qed.
Lemma gauge {X:Set} f:rename i(@RadixVerdictWire.field X f)=rename(@RadixVerdictExecute.source b)(RadixMasterHeader.blank b f).
Proof. induction f;[reflexivity|change(@node label X(RadixVerdictExecute.gauge b true)[rename i(RadixVerdictWire.field f)]=node(RadixVerdictExecute.gauge b true)[rename(@RadixVerdictExecute.source b)(RadixMasterHeader.blank b f)]);now rewrite IHf]. Qed.
Lemma tags d s:RadixVerdictExecute.native_data d=Some s->i(RadixVerdictWire.D d)=k s.
Proof. unfold RadixVerdictExecute.wire;intro E;rewrite E;reflexivity. Qed.
Definition socket {X:Set} q xs(out:term RadixLevelHost.symbol X)(next:term label X):=let w:=NetBits.width(S b)q in let coord:=RadixScatterNextInputs.field_for_words q in let rw:=RadixCatalogCost.field_bits(S b)q in
 equation(rename i(RadixVerdictWire.roots(w+5)xs))(node(i(RadixVerdictWire.C RadixVerdictWire.Count))[node(i(RadixVerdictWire.C RadixVerdictWire.CountReturn))[rename(@RadixVerdictExecute.source b)(RadixMasterHeader.blank b coord);rename(@RadixVerdictExecute.source b)(RadixMasterHeader.blank b rw);rename k out;next]]).
Definition delivered {X:Set} q parents(out:term RadixLevelHost.symbol X)(next:term label X):=let coord:=RadixScatterNextInputs.field_for_words q in let rw:=RadixCatalogCost.field_bits(S b)q in
 equation(node(RadixVerdictExecute.Reply b RadixVerdictWire.Packed)[rename(@RadixVerdictExecute.source b)(RadixMasterHeader.blank b coord);rename(@RadixVerdictExecute.source b)(RadixMasterHeader.blank b rw);rename k(RadixCatalogVerdict.verdict_ports(S b)q parents out)])next.
Theorem prepared {X:Set} q xs(out:term RadixLevelHost.symbol X)(next:term label X):
 let w:=NetBits.width(S b)q in 0<length xs<=RadixCatalogRun.size_bound q->Forall(RadixVerdictRows.ok(w+5))xs->
 exists parents steps,seq_of parents=map RadixVerdictJoin.pair_roots xs /\ leaves parents=length xs /\height parents<=RadixVerdictJoin.hwidth(length xs) /\
 RadixScatterNextLinearTrace.line(@RadixVerdictExecute.pos b)(@RadixVerdictExecute.table b)(socket q xs out next)steps(delivered q parents out next) /\steps<=2000*(q+1)*(w+5).
Proof. intros w Size Fit;destruct(@RadixVerdictAdapter.prepared label i k (@RadixVerdictExecute.pos b)(@RadixVerdictExecute.table b)(@RadixVerdictExecute.wire_pol b)(@RadixVerdictExecute.wire_hit b)tags X(S b)q xs out next ltac:(lia)Size Fit)as[pr[steps[Seq[L[H[Run K]]]]]].
 unfold RadixVerdictAdapter.socket,RadixVerdictAdapter.delivered in Run;rewrite !gauge in Run;exists pr,steps;repeat first[assumption|split]. Qed.
Lemma work_per_stream q:2000*(q+1)*(NetBits.width(S b)q+5)<=(24*1000)*(b+6)*(Serial.bits(S b)q+1).
Proof. destruct q as[|q];[change(2000*1*(S b*1+5)<=(24*1000)*(b+6)*(0+1));lia|].
 set(w:=NetBits.width(S b)(S q));change(2000*(S q+1)*(w+5)<=(24*1000)*(b+6)*(S q*w+1)).
 assert(W:0<w)by(unfold w,NetBits.width;apply Nat.mul_pos_pos;[lia|apply NetBits.exponent_pos]).
 assert(G:(S q+1)*(w+5)<=(2*S q)*(6*w))by(apply Nat.mul_le_mono;lia).
 assert(H:12*(S q*w)<=12*(S q*w+1))by lia.
 assert(Small:2000*(S q+1)*(w+5)<=(24*1000)*(S q*w+1))by nia.
 eapply Nat.le_trans;[exact Small|apply Nat.mul_le_mono_r;lia]. Qed.
End Actual.
Print Assumptions prepared.
