From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetAdd NetVector Serial CompactScope CompactRecords RecordCodec RAMPreparedFile RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection RAMPortGraft.
From PTSrk.ExplicitPTS.research Require RadixGroundPorts RadixFinalSeedLine RadixFinalMeet RadixVerdictFeed RadixExecuteSeed RadixSeedFeedNative RadixCatalogVerdict RadixScatterNextInputs.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Section Suffix.
Variable b:nat.
Local Abbreviation T:=(RadixFinalPorts.label b).
Local Abbreviation k:=(@RadixFinalPorts.native b).
Local Abbreviation j:=(@RadixFinalPorts.source b).
Local Abbreviation i:=(@RadixFinalPorts.master b).
Local Abbreviation p:=(@RadixFinalPorts.pos b).
Local Abbreviation a:=(@RadixFinalPorts.aux b).
Local Abbreviation t:=(@RadixFinalPorts.table b).
Local Abbreviation v:=(@RadixFinalPorts.verdict b).
Local Abbreviation s:=(@RadixFinalPorts.seed b).
Local Abbreviation raw:=(fun x=>v(@RadixVerdictExecute.Base b(@RadixExecutePorts.raw b x))).
Local Abbreviation phys:=(RAMPortTrace.path p t).
Local Abbreviation own:=(RadixPositiveErase.owned p a 4).
Local Abbreviation w q:=(NetBits.width(S b)q).
Local Abbreviation f q:=(RadixScatterNextInputs.field_for_words q).
Local Abbreviation rw q:=(RadixCatalogCost.field_bits(S b)q).
Lemma program {A:Set} q os:@RadixFinalMeet.program b A q os=rename k(RadixLevelDriver.program(RadixLevelGather.aw(f q))(rw q)(RadixCatalogRun.schedule os q 0(RadixCatalog.exponent os))).
Proof. unfold RadixFinalMeet.program,RadixScatterNextFinish.native_program;rewrite rename_twice;reflexivity. Qed.
Lemma tokens q lib m rs rr bank:RadixFinalMeet.tokens b q lib m rs rr bank=rename raw(RadixSliceRun.words(RadixSliceForest.operand_words(w q+5)(RadixOperands.file_operands lib))).
Proof. set(u:=fun x=>v(@RadixVerdictExecute.Base b x));pose proof(f_equal (@rename _ _ u unit)(@RadixExecuteSeed.from_slice b (S(S(S(w q))))lib m rs rr bank))as R;rewrite !rename_twice in R;
 replace(w q+5)with(S(S(S(S(S(w q))))))by lia;exact R. Qed.
Lemma gauge {A:Set}n:@RadixFinalMeet.fields b A n=rename s(RadixSeedFeed.gauge n).
Proof. induction n;[reflexivity|lazymatch goal with |- _ = ?rhs=>change(node(s(RadixSeedFeed.Gauge true))[@RadixFinalMeet.fields b _ n]=rhs)end;rewrite IHn;reflexivity]. Qed.
Lemma output {A:Set} f0 r tr(o:term RadixLevelHost.symbol A):RadixSeedFeedNative.output k f0 r tr(rename k o)=place k(RadixGatherSeedHost.input r f0 tr o).
Proof. unfold RadixSeedFeedNative.output,RadixGatherSeedHost.input,graft;destruct tr;cbn [place rename sub_graph sub_term map];unfold RadixGatherSeedHost.obj,RadixInstalledRank.counter;rewrite !RadixOpenPorts.lit_term,!RadixReplyTraversal.sub_material;reflexivity. Qed.
Lemma seed ws lib m rs rr bank(o:term RadixLevelHost.symbol unit):CompactRecords.parse(RecordCodec.records ws)=Some lib->
 let q:=length ws in let os:=RadixOperands.file_operands lib in Forall(fun n=>n<2^w q)ws->
 exists d,RadixScatterNextLinearTrace.line p t(@RadixFinalPorts.begin_ b _(@RadixFinalMeet.fields b _(f q))(@RadixFinalMeet.fields b _(rw q))(@RadixFinalMeet.program b _ q os)(RadixFinalMeet.tokens b q lib m rs rr bank)(rename k o))d
 (place k(RadixCatalogVerdict.seeded(S b)q os RadixCatalogRelease.empty o)) /\ d<=120*(q+1)*(w q+5).
Proof. intros Parse q os Values;set(next:=RadixLevelDriver.loop(RadixLevelDriver.program(RadixLevelGather.aw(f q))(rw q)(RadixCatalogRun.schedule os q 0(RadixCatalog.exponent os)))RadixCatalogRelease.empty o).
 destruct(@RadixFinalSeedLine.serial T s raw k p t(@RadixExecutePorts.seed_pol b)(@RadixFinalPorts.seed_hit b)
 ltac:(intro x;exact(f_equal (fun z=>v(@RadixVerdictExecute.Base b z))(@RadixExecuteSeed.read b x)))
 ltac:(intro x;exact(f_equal (fun z=>v(@RadixVerdictExecute.Base b z))(@RadixExecuteSeed.write b x)))eq_refl
 unit(S b)ws lib(rename k next)Parse ltac:(lia)Values)as[d[P Bound]].
 exists d;split;[|exact Bound]. rewrite output in P;unfold RadixFinalPorts.begin_;rewrite program,tokens,!gauge;exact P. Qed.
Definition socket q lib m rs rr bank(residual:term T unit):=let os:=RadixOperands.file_operands lib in
 @RadixFinalMeet.resume b _(@RadixFinalMeet.program b _ q os)(RadixFinalMeet.tokens b q lib m rs rr bank)(@RadixFinalMeet.fields b _(f q))(@RadixFinalMeet.fields b _(rw q))residual(var tt).
Lemma root_wires f x:RAMPortGraph.names(@RadixResolveRun.root unit f x)=[].
Proof. destruct x;unfold RadixResolveRun.root,RadixResolvePorts.out,RadixResolveWords.num;cbn [RAMPortGraph.names flat_map];now rewrite !RadixGroundPorts.word. Qed.
Lemma row_wires f xs:RAMPortGraph.names(@RadixResolveRun.roots unit f xs)=[].
Proof. induction xs as[|[u v0]xs IH];[reflexivity|cbn[RadixResolveRun.roots RadixResolvePorts.out RAMPortGraph.names flat_map];now rewrite !root_wires,IH]. Qed.
Lemma settled {H:Set}(incl:T->H) f0 xs l rt marker(next:term T unit):
 graft (fun x=>incl(RadixFinalPorts.resolve b x))(fun _:unit=>rename incl next) (RadixResolveRun.done_ f0 xs l rt marker(var tt))=
 place incl(@RadixFinalMeet.built b _ f0 xs l rt marker next).
Proof.
 unfold graft,RadixResolveRun.done_,RadixFinalMeet.built,RadixResolvePorts.c;cbn[place rename sub_graph sub_term map];rewrite !rename_twice.
 assert(S:forall t0:term RadixResolvePorts.label unit,RAMPortGraph.names t0=[]->sub_term (fun _:unit=>rename incl next)(rename(fun x=>incl(RadixFinalPorts.resolve b x))t0)=rename(fun x=>incl(RadixFinalPorts.resolve b x))t0).
 { intros t0 N;apply RadixGroundPorts.inert,N. }
 assert(MM:forall z,RAMPortGraph.names(@RadixResolveWords.memory unit z)=[])by(intro;unfold RadixResolveWords.memory,RadixChoiceQuery.store,RadixChoiceWords.store;rewrite !free_port;apply RadixGroundPorts.trie).
 unfold RadixResolveWords.num;rewrite !S by (first[apply row_wires|apply MM|apply RadixGroundPorts.word]);reflexivity. Qed.
Definition agreed lib xs:=let os:=RadixOperands.file_operands lib in let old:=RadixPaddedGather.old_catalog os(RadixCatalog.exponent os) in
 forallb(RadixVerdictRoots.agree old)(map RadixVerdictJoin.pair_roots xs).
Lemma home q n:n<=RadixCatalogRun.size_bound q->RadixVerdictJoin.hwidth n<=RadixCatalogRun.width_bound(S b)q.
Proof. intro N;set(e:=NetBits.exponent q);pose proof(NetBits.ex_bound q)as[_ U];fold e in U;pose proof(NetBits.exponent_pos q)as E;fold e in E.
 transitivity (4+e);[unfold RadixVerdictJoin.hwidth;apply Nat.log2_up_le_pow2;[lia|];rewrite Nat.pow_add_r;change(2^4)with 16;unfold RadixCatalogRun.size_bound in N;lia|unfold RadixCatalogRun.width_bound;fold e;nia]. Qed.
Section Installed.
Context {H:Set}(incl:T->H)(hp:H->bool)(ht:H->H->option(graph@{Set Set Set Set} H nat)).
Hypotheses (polar:forall x,hp(incl x)=p x)(hit:forall x y g,t x y=Some g->ht(incl x)(incl y)=Some(place incl g)).
Local Abbreviation nh:=(fun x=>incl(k x)).
Hypothesis exact_native:forall x y,ht(nh x)(nh y)=option_map(place nh)(RadixLevelHost.table x y).
Lemma lifted {A:Set}(g z:graph T A)d:RadixScatterNextLinearTrace.line p t g d z->RAMPortTrace.path hp ht(place incl g)d d(place incl z).
Proof. intro L;pose proof(@RadixScatterNextLinearTrace.install _ _ _ _ incl p hp t ht polar hit (@var H A) _ _ _ L)as P;unfold graft in P;rewrite !graph_id in P;apply RadixScatterNextLinearTrace.trace,P. Qed.
Lemma installed_native {A:Set}(g z:graph RadixLevelHost.symbol A)d u:RAMPortTrace.path RadixLevelHost.positive RadixLevelHost.table g d u z->RAMPortTrace.path hp ht(place incl(place k g))d u(place incl(place k z)).
Proof. rewrite !place_twice;induction 1;[constructor|eapply RAMPortTrace.step;[apply(@disjoint_round _ _ nh _ _ _ _ (fun x=>polar(k x))exact_native);eassumption|assumption]]. Qed.
Theorem run:exists C,forall ws lib m rs rr bank xs l rt marker residual J,
 CompactRecords.parse(RecordCodec.records ws)=Some lib->
 let q:=length ws in let n:=Serial.bits(S b)q in Forall(fun x=>x<2^w q)ws->
 0<length xs<=RadixCatalogRun.size_bound q->Forall(RadixVerdictRows.ok(w q+5))xs->
 Forall(RadixVerdictRoots.fits(rw q)(f q))(map RadixVerdictJoin.pair_roots xs)->
 own residual=true->@RadixFinalMeet.mass b _(w q+5)l rt marker residual<=J->
 exists d work,RAMPortTrace.path hp ht(place incl(@RadixFinalMeet.built b _(w q+5)xs l rt marker(socket q lib m rs rr bank residual)))d work
 (place incl(@RadixFinalPorts.flag b _(agreed lib xs)(var tt))) /\d<=C*(n+1)+2*J /\work<=C*(n+1)*Nat.log2_up(n+2)+2*J.
Proof. destruct(@RadixCatalogVerdict.programmed unit(S b)ltac:(lia))as[K Native].
 set(M:=24*1000*(b+6));exists(K+2*M+3);intros ws lib m rs rr bank xs l rt marker residual J Parse q n Values Count Fit Ok Own Mass.
 set(os:=RadixOperands.file_operands lib);unfold socket;fold q os.
 destruct(@RadixFinalMeet.drain b unit(w q+5)xs l rt marker(@RadixFinalMeet.program b _ q os)(RadixFinalMeet.tokens b q lib m rs rr bank)(@RadixFinalMeet.fields b _(f q))(@RadixFinalMeet.fields b _(rw q))residual(var tt)Own)as[e[Clean E]].
 destruct(@RadixFinalMeet.prep b unit q xs(@RadixFinalMeet.program b _ q os)(RadixFinalMeet.tokens b q lib m rs rr bank)(var tt)Count Fit)as[pr[h[Seq[L[Height[P B]]]]]].
 destruct(@seed ws lib m rs rr bank(RadixCatalogVerdict.verdict_ports(S b)q pr(var tt))Parse Values)as[s0[S0 SB]].
 assert(OS:RadixCatalog.operands_size os<=q)by(apply(@RadixAtlasFields.pin_bound ws lib Parse)).
 assert(Codes:Forall(fun x=>x<2^rw q)(RadixCatalog.catalog_bank os)).
 { pose proof(@RadixCatalogCost.catalog_labels_fit _ _ (w q) Parse (@RAMPreparedFile.payloads_fit ws (w q) Values))as U;
 eapply Forall_impl;[|exact U];intros x Hx;eapply Nat.lt_le_trans;[exact Hx|apply Nat.pow_le_mono_r;unfold RadixCatalogCost.field_bits,NetBits.width;pose proof(NetBits.exponent_pos q);nia]. }
 destruct(@Native q os pr(var tt) OS Codes ltac:(rewrite Seq;exact Ok) ltac:(lia) ltac:(eapply Nat.le_trans;[exact Height|apply home;lia]))as[d[z[N[D W]]]].
 pose proof(installed_native N)as Last;rewrite Seq in Last;exists(e+(h+(s0+d))),(e+(h+(s0+z)));split.
 - eapply RAMPortTrace.link;[apply lifted,Clean|];eapply RAMPortTrace.link;[apply lifted,P|];eapply RAMPortTrace.link;[apply lifted,S0|exact Last].
 - fold q n in D,W,B,SB;pose proof(@RadixVerdictFeed.work_per_stream b q)as Words;fold M n in Words.
   assert(Sum:h+s0<=2*(2000*(q+1)*(w q+5)))by nia.
   assert(HL:1<=Nat.log2_up(n+2))by(change(Nat.log2_up 2<=Nat.log2_up(n+2));apply Nat.log2_up_le_mono;lia).
   split;rewrite !Nat.mul_add_distr_r;nia. Qed.
End Installed.
End Suffix.
Print Assumptions run.
