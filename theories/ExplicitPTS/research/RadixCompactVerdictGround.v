From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetBits NetVector RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection RAMPortGraft.
From PTSrk.ExplicitPTS.research Require RadixCompactStores RadixCompactRaw RadixCompactPrepared RadixArchiveResidual RadixFinalFile RadixCompactRelease.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Lemma coherent {S:Set}(s:S)(t:term S unit):(forall f:unit->term S unit,sub_term f t=t)->names t=[].
Proof. intro H;rewrite <-(H(fun _=>node s[])),wires_sub;induction(names t);cbn;auto. Qed.
Lemma program b q os:names(@RadixFinalMeet.program b unit q os)=[].
Proof. unfold RadixFinalMeet.program;rewrite free_port;eapply(coherent(RadixScatterNextMaster.Ctl RadixScatterNextMaster.Begin));intro;apply RadixScatterNextInstalled.sub_program. Qed.
Lemma fields b n:names(@RadixFinalMeet.fields b unit n)=[].
Proof. rewrite RadixFinalRun.gauge,free_port;induction n;[reflexivity|change(names(@RadixSeedFeed.gauge unit n)++[]=[]);now rewrite IHn]. Qed.
Lemma token_word bs:names(@RadixSliceRun.bytes unit bs)=[].
Proof. induction bs;[reflexivity|change(names(@RadixSliceRun.bytes unit bs)++[]=[]);now rewrite IHbs]. Qed.
Lemma token_list ts:names(@RadixSliceRun.words unit ts)=[].
Proof. induction ts;[reflexivity|change(names(@RadixSliceRun.bytes unit a)++names(@RadixSliceRun.words unit ts)++[]=[]);now rewrite token_word,IHts]. Qed.
Lemma tokens b q lib m rs rr bank:names(RadixFinalMeet.tokens b q lib m rs rr bank)=[].
Proof. rewrite RadixFinalRun.tokens,free_port;apply token_list. Qed.
Lemma emitted {A:Set} f xs:names(@RadixFileDemands.stream A f xs)=[].
Proof. induction xs as[|[b|i j key cl]xs IH];[reflexivity|change(names(@RadixFileDemands.stream A f xs)++[]=[]);now rewrite IH|];cbn[RadixFileDemands.stream RadixResolvePorts.inp names flat_map];unfold RadixResolveWords.num;now rewrite !RadixGroundPorts.word,IH. Qed.
Lemma memory {A:Set} t:names(@RadixResolveWords.memory A t)=[].
Proof. unfold RadixResolveWords.memory,RadixChoiceQuery.store;rewrite !free_port;apply RadixGroundPorts.store. Qed.
Section Ground.
Variable b:nat.
Local Abbreviation R:=(RadixCompactRelease.label b).
Local Abbreviation final:=(@RadixCompactRelease.final b).
Local Abbreviation resolver:=(@RadixCompactRelease.resolver b).
Local Abbreviation old:=(@RadixParkHost.old b).
Local Abbreviation base:=(@RadixCompactWidthHost.base b).
Local Abbreviation j:=(@RadixCompactRelease.Old b).
Local Abbreviation pk:=(@RadixParkHost.park b).
Local Abbreviation req:=(fun x=>old(@RadixFinalPorts.resolve b x)).
Local Abbreviation sock:=(fun x=>old(@RadixFinalPorts.Old b(@RadixIndexHost.socket b x))).
Local Abbreviation d q lib m rs rr bank:=(RadixParkSource.source(RadixParkSource.data b q lib m rs rr bank)).
Local Abbreviation f q:=(5+NetBits.width(S b)q).
Local Abbreviation os lib:=(RadixOperands.file_operands lib).
Local Abbreviation db q lib rs:=(RadixChoicePresence.lookup(f q)rs(os lib)).
Local Abbreviation marker q rs:=(RadixClassGroups.name(f q)rs AdaptiveMarker.marker).
Definition hold(t:term(RadixParkHost.label b)unit):=rename j(sub_term(fun _:unit=>@RadixCompactRaw.out (RadixCompactWidthHost.label b)b base)(rename base t)).
Definition socket q lib m rs rr bank n:=rename j(RadixArchiveFields.child n(sub_term(fun _:unit=>@RadixCompactRaw.out (RadixCompactWidthHost.label b)b base)(rename base(RadixCompactPrepared.resume b q lib m rs rr bank)))).
Lemma kept {S:Set}(k:S->RadixParkHost.label b)(t:term S unit):names t=[]->hold(rename k t)=rename(fun x=>j(base(k x)))t.
Proof. intro Ground;unfold hold;rewrite rename_twice,RadixGroundPorts.inert by exact Ground;now rewrite rename_twice. Qed.
Definition archive q lib m rs rr bank:=let rows:=RadixParkSource.viewdb b q lib rs in
 RadixParkOpen.archive pk(d q lib m rs rr bank)(RadixIndexWiring.field sock(f q)(length rows))(RadixIndexWiring.field sock(f q)(RadixChoiceBuild.mass rows)).
Definition assoc q lib m rs rr bank:=RadixParkOpen.assoc(d q lib m rs rr bank).
Definition nil_:=@RadixParkOpen.s (RadixParkHost.label b) unit pk RadixParkPorts.MemEnd[].
Lemma past q lib m rs rr bank:let output:=db q lib rs in let k:=f q in
 socket q lib m rs rr bank 4=@RadixCompactRelease.p b unit RadixParkPorts.Past[rename resolver(RadixResolveWords.memory(fst output));rename resolver(RadixResolveWords.memory(snd output));rename resolver(RadixResolveWords.num RadixResolvePorts.Mem k 0);rename resolver(RadixResolveWords.word RadixResolvePorts.Mem(marker q rs))].
Proof. intros output k;lazymatch goal with |- _ = ?rhs=>change(@RadixCompactRelease.p b unit RadixParkPorts.Past[hold(RadixIndexWiring.store_ sock(fst output));hold(RadixIndexWiring.store_ sock(snd output));hold(RadixIndexWiring.word sock(digits k 0));hold(RadixParkOpen.mem pk(marker q rs))]=rhs)end.
 f_equal;repeat (apply f_equal2;[|]);try reflexivity.
 all:etransitivity;[apply(f_equal hold);first[apply RadixCompactStores.lookup|apply RadixCompactStores.gauge|apply RadixCompactStores.marker]|].
 all:apply kept;first[apply memory|apply RadixGroundPorts.word]. Qed.
Lemma front q lib m rs rr bank:socket q lib m rs rr bank 5=@RadixCompactRelease.p b unit RadixParkPorts.Front[rename final(@RadixFinalMeet.program b unit q(os lib));rename final(@RadixFinalMeet.fields b unit(RadixScatterNextInputs.field_for_words q));rename final(@RadixFinalMeet.fields b unit(RadixCatalogCost.field_bits(S b)q));rename final(RadixFinalMeet.tokens b q lib m rs rr bank)].
Proof. set(data:=d q lib m rs rr bank);lazymatch goal with |- _ = ?rhs=>change(@RadixCompactRelease.p b unit RadixParkPorts.Front[hold(RadixParkOpen.program data);hold(RadixParkOpen.coordinate data);hold(RadixParkOpen.rank_bits data);hold(RadixParkOpen.tokens data)]=rhs)end.
 unfold data;rewrite RadixCompactStores.program,RadixCompactStores.coordinate,RadixCompactStores.rank_bits,RadixCompactStores.tokens;rewrite !kept by first[apply program|apply fields|apply tokens];reflexivity. Qed.
Lemma saved q lib m rs rr bank:socket q lib m rs rr bank 6=@RadixCompactRelease.p b unit RadixParkPorts.Resume[hold(archive q lib m rs rr bank);hold(assoc q lib m rs rr bank);rename final(@RadixFinalGraft.output b unit(var tt));hold nil_].
Proof. reflexivity. Qed.
Lemma scraps q lib m rs rr bank:@RadixCompactRelease.pair b unit(hold(archive q lib m rs rr bank))(@RadixCompactRelease.pair b unit(hold(assoc q lib m rs rr bank))(hold nil_))=rename final(RadixArchiveResidual.residual b q lib m rs rr bank).
Proof. change(hold(RadixParkOpen.pair pk(archive q lib m rs rr bank)(RadixParkOpen.pair pk(assoc q lib m rs rr bank)nil_))=rename final(RadixArchiveResidual.residual b q lib m rs rr bank));unfold archive,assoc,nil_;rewrite <-RadixArchiveResidual.complete;apply kept;apply(@RadixArchiveMass.owned_closed _ _ (@RadixFinalPorts.pos b)(@RadixFinalPorts.aux b)4),RadixArchiveResidual.positive. Qed.
End Ground.
Print Assumptions past.
Print Assumptions front.
Print Assumptions saved.
Print Assumptions scraps.
