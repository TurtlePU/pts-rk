From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetVector PRAMPortData RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection.
From PTSrk.ExplicitPTS.research Require RadixParkSource RadixParkGarbage RadixFinalMeet.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Lemma literal_word {S A B:Set}(j:RadixRAMTrie.label->S)(f:A->term S B) bs:
 sub_term f(rename j(@RadixRAMTrie.word A bs))=rename j(@RadixRAMTrie.word B bs).
Proof. induction bs;[reflexivity|];change(@node S B(j(RadixRAMTrie.hd(Digit a)))[sub_term f(rename j(RadixRAMTrie.word bs))]=node(j(RadixRAMTrie.hd(Digit a)))[rename j(RadixRAMTrie.word bs)]);now rewrite IHbs. Qed.
Lemma literal_value {S A B:Set}(j:RadixRAMTrie.label->S)(f:A->term S B) v:
 sub_term f(rename j(@RadixRAMTrie.payload A v))=rename j(@RadixRAMTrie.payload B v).
Proof. destruct v as[[s a]v];cbn[RadixRAMTrie.payload sub_term rename map];now rewrite !literal_word. Qed.
Lemma literal_store {S A B:Set}(j:RadixRAMTrie.label->S)(f:A->term S B) t:
 sub_term f(rename j(@RadixRAMTrie.store A t))=rename j(@RadixRAMTrie.store B t).
Proof. induction t;cbn [RadixRAMTrie.store sub_term rename map];rewrite ?IHt1,?IHt2,?literal_value;reflexivity. Qed.
Section Stored.
Variable b:nat.
Local Abbreviation T:=(RadixParkHost.label b).
Local Abbreviation prev:=(@RadixParkHost.old b).
Local Abbreviation i:=(fun x=>prev(@RadixFinalPorts.Old b x)).
Local Abbreviation src:=(@RadixIndexHost.source b).
Local Abbreviation socket:=(fun x=>i(@RadixIndexHost.socket b x)).
Local Abbreviation req:=(fun x=>prev(@RadixFinalPorts.resolve b x)).
Local Abbreviation mem:=(fun s=>prev(@RadixFinalPorts.source b(@RadixMasterFeed.Front b(RadixVerdictExecute.side s)))).
Local Abbreviation d q lib m rs rr bank:=(RadixParkSource.source(RadixParkSource.data b q lib m rs rr bank)).
Definition store(t:RadixRAMTrie.trie):=rename mem(@RadixRAMTrie.store unit t).
Lemma positioned t:rename i(rename src(@RadixParkGarbage.positioned b(RadixPositionScan.store t)))=store t.
Proof. unfold RadixParkGarbage.positioned,RadixMasterSocket.draw,RadixPositionScan.store,store;rewrite !rename_twice,literal_store,!rename_twice;reflexivity. Qed.
Lemma origins q lib m rs rr bank:let k:=3+NetBits.width(S b)q in RadixParkOpen.origin_db(d q lib m rs rr bank)=store(RadixPositionTable.origin_db k lib).
Proof. intro k;apply positioned. Qed.
Lemma positions q lib m rs rr bank:let f:=5+NetBits.width(S b)q in RadixParkOpen.position_db(d q lib m rs rr bank)=store(RadixPositionTable.position_db f rs(RadixJointBounds.forest lib)).
Proof. intro f;apply positioned. Qed.
Lemma pool q lib m rs rr bank:let k:=3+NetBits.width(S b)q in RadixParkOpen.pool(d q lib m rs rr bank)=store(RadixPoolDirectory.store_for k lib).
Proof. intro k;set(t:=RadixPoolDirectory.store_for k lib).
 change(rename i(rename src(rename(@RadixMasterFeed.Front b)(RadixSerialCatalogBank.sub(@RadixPoolSteps.mstore unit t))))=store t).
 unfold RadixSerialCatalogBank.sub,RadixPoolSteps.mstore,RadixPositionScan.store,store;rewrite !rename_twice;reflexivity. Qed.
Lemma output q lib m rs rr bank:RadixParkOpen.out(d q lib m rs rr bank)=var tt. Proof. reflexivity. Qed.
Lemma program q lib m rs rr bank:RadixParkOpen.program(d q lib m rs rr bank)=rename prev(@RadixFinalMeet.program b unit q(RadixOperands.file_operands lib)).
Proof. unfold RadixFinalMeet.program;lazymatch goal with |- _=rename _ (rename _ ?t) =>change(rename i(rename(@RadixIndexHost.master b)t)=rename prev(rename(@RadixFinalPorts.master b)t))end;rewrite !rename_twice;reflexivity. Qed.
Lemma coordinate q lib m rs rr bank:RadixParkOpen.coordinate(d q lib m rs rr bank)=rename prev(@RadixFinalMeet.fields b unit(RadixScatterNextInputs.field_for_words q)).
Proof. unfold RadixFinalMeet.fields;lazymatch goal with |- _=rename _ (rename _ ?t) =>change(rename i(rename src t)=rename prev(rename(@RadixFinalPorts.source b)t))end;rewrite !rename_twice;reflexivity. Qed.
Lemma rank_bits q lib m rs rr bank:RadixParkOpen.rank_bits(d q lib m rs rr bank)=rename prev(@RadixFinalMeet.fields b unit(RadixCatalogCost.field_bits(S b)q)).
Proof. replace(RadixCatalogCost.field_bits(S b)q)with(NetBits.width(S b)q+4*NetBits.exponent q)by(unfold RadixCatalogCost.field_bits,NetBits.width;nia);unfold RadixFinalMeet.fields;lazymatch goal with |- _=rename _ (rename _ ?t) =>change(rename i(rename src t)=rename prev(rename(@RadixFinalPorts.source b)t))end;rewrite !rename_twice;reflexivity. Qed.
Lemma tokens q lib m rs rr bank:RadixParkOpen.tokens(d q lib m rs rr bank)=rename prev(@RadixFinalMeet.tokens b q lib m rs rr bank).
Proof. unfold RadixFinalMeet.tokens;lazymatch goal with |- _=rename _ (rename _ ?t) =>change(rename i(rename src t)=rename prev(rename(@RadixFinalPorts.source b)t))end;rewrite !rename_twice;reflexivity. Qed.
Lemma lookup t:RadixIndexWiring.store_ socket t=rename req(@RadixResolveWords.memory unit t).
Proof. unfold RadixIndexWiring.store_,RadixResolveWords.memory,RadixChoiceQuery.store,RadixChoiceWords.store;rewrite !rename_twice;reflexivity. Qed.
Lemma marker bs:@RadixParkOpen.mem T unit(@RadixParkHost.park b)bs=rename req(RadixResolveWords.word RadixResolvePorts.Mem bs).
Proof. induction bs;[reflexivity|cbn[RadixParkOpen.mem RadixResolveWords.word rename map];now rewrite IHbs]. Qed.
Lemma gauge bs:RadixIndexWiring.word socket bs=rename req(RadixResolveWords.word RadixResolvePorts.Mem bs).
Proof. induction bs;[reflexivity|]. exact(f_equal(fun z=>@node T unit(req(RadixResolvePorts.digit RadixResolvePorts.Mem a))[z])IHbs). Qed.
End Stored.
Print Assumptions origins.
Print Assumptions lookup.
