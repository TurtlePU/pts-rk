From Stdlib Require Import Arith.PeanoNat Lists.List Sorting.Permutation Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetALU NetAdd NetVector Serial CompactRecords CompactScope RecordCodec RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection RAMPortGraft.
From PTSrk.ExplicitPTS.research Require RadixCompactVerdictGround RadixFinalFile RadixMapped.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Section Release.
Variable b:nat.
Local Abbreviation R:=(RadixCompactRelease.label b).
Local Abbreviation final:=(@RadixCompactRelease.final b).
Local Abbreviation resolver:=(@RadixCompactRelease.resolver b).
Local Abbreviation ret q lib m rs rr bank:=(RadixCompactVerdictGround.socket b q lib m rs rr bank).
Local Abbreviation residual q lib m rs rr bank:=(RadixArchiveResidual.residual b q lib m rs rr bank).
Local Abbreviation w q:=(NetBits.width(S b)q).
Local Abbreviation f q:=(5+w q).
Local Abbreviation os lib:=(RadixOperands.file_operands lib).
Local Abbreviation db q lib rs:=(RadixChoicePresence.lookup(f q)rs(os lib)).
Local Abbreviation marker q rs:=(RadixClassGroups.name(f q)rs AdaptiveMarker.marker).
Definition start q lib m rs rr bank jobs:=let st:=ret q lib m rs rr bank in
 equation(@RadixCompactRelease.c b unit RadixCompactRelease.Jobs[rename resolver(@RadixFileDemands.stream unit(f q)jobs)])(@RadixCompactRelease.c b unit RadixCompactRelease.Finish[st 4;st 5;st 6]).
Definition resolved q lib m rs rr bank jobs:=let k:=f q in let data:=db q lib rs in
 equation(node(resolver(RadixResolvePorts.In(RadixResolvePorts.Guard true)))[rename resolver(@RadixFileDemands.stream unit k jobs)])
 (node(resolver(RadixResolvePorts.C RadixResolvePorts.Next))[rename resolver(RadixResolveWords.memory(fst data));rename resolver(RadixResolveWords.memory(snd data));rename resolver(RadixResolveWords.word RadixResolvePorts.Mem(marker q rs));rename resolver(RadixResolveWords.num RadixResolvePorts.Mem k 0);rename final(@RadixFinalRun.socket b q lib m rs rr bank(residual q lib m rs rr bank))]).
Lemma released q lib m rs rr bank jobs:RadixBackendWire.path(@RadixCompactRelease.pos b)(@RadixCompactRelease.table b)(start q lib m rs rr bank jobs)4 4(resolved q lib m rs rr bank jobs).
Proof. unfold start;cbv zeta;rewrite RadixCompactVerdictGround.past,RadixCompactVerdictGround.front,RadixCompactVerdictGround.saved.
 lazymatch goal with |- RadixBackendWire.path _ _ (equation (_ _ _ [?js]) (_ _ _ [_ _ _ [?l;?r;?g;?m0];_ _ _ [?pr;?c;?rw;?tok];_ _ _ [?ar;?as0;?out;?nil]])) _ _ _=>pose proof(@RadixCompactRelease.release b unit js l r g m0 pr c rw tok ar as0 out nil)as Run end.
 unfold RadixCompactRelease.next in Run;rewrite RadixCompactVerdictGround.scraps in Run;exact Run. Qed.
Lemma parsed q lib m rs rr bank jobs:RadixFinalFile.entry final q lib m rs rr bank jobs(residual q lib m rs rr bank)=resolved q lib m rs rr bank jobs.
Proof. unfold RadixFinalFile.entry,resolved,RadixFileRows.entry,RadixResolvePorts.go,graft;cbv zeta;replace(w q+5)with(f q)by lia.
 cbn[RadixFileDemands.stream RadixResolvePorts.inp RadixResolvePorts.c place sub_graph rename sub_term map]. unfold RadixResolveWords.num;
 rewrite !RadixGroundPorts.inert by first[apply RadixCompactVerdictGround.emitted|apply RadixCompactVerdictGround.memory|apply RadixGroundPorts.word];reflexivity. Qed.
Lemma ambient {H:Set}(j:R->H)q lib m rs rr bank jobs:place j(resolved q lib m rs rr bank jobs)=RadixFinalFile.entry(fun x=>j(final x))q lib m rs rr bank jobs(residual q lib m rs rr bank).
Proof. rewrite <-parsed;unfold RadixFinalFile.entry,graft;cbv zeta;rewrite plugging,place_twice;apply graph_ext;intro u;now rewrite rename_twice. Qed.
Context {H:Set}(j:R->H)(hp:H->bool)(ht:H->H->option(graph@{Set Set Set Set} H nat)).
Hypotheses(pol:forall x,hp(j x)=RadixCompactRelease.pos x)(hit:forall p n g,RadixCompactRelease.table p n=Some g->ht(j p)(j n)=Some(place j g)).
Local Abbreviation incl:=(fun x=>j(final x)).
Hypothesis natives:forall p n,let natv:=fun x=>incl(@RadixFinalPorts.native b x)in ht(natv p)(natv n)=option_map(place natv)(RadixLevelHost.table p n).
Lemma final_hit p n g:RadixFinalPorts.table p n=Some g->ht(incl p)(incl n)=Some(place incl g).
Proof. intro F;pose proof(@RadixCompactWidthHost.base_hit b _ _ _ (@RadixParkRestart.active b _ _ _ (@RadixParkHost.keeps b _ _ _ F)))as G.
 assert(E:RadixCompactRelease.table(final p)(final n)=Some(place final g)).
 { unfold RadixCompactRelease.final;cbn[RadixCompactRelease.table];rewrite G;cbn[option_map];now rewrite !place_twice. }
 pose proof(@hit _ _ _ E)as L;now rewrite place_twice in L. Qed.
Theorem run:exists C,forall ws lib m rs rr ids bank reqs jobs,
 let q:=length ws in let n:=Serial.bits(S b)q in let k:=f q in let ts:=RadixJointBounds.forest lib in let output:=db q lib rs in
 Forall(fun x:list bool=>length x=w q)ws->RadixBackendScope.accepted false ws=true->NetWords.regular(Nat.log2_up q)bank->NetWords.words bank=map NetBits.stream ws++repeat NetWords.Blank(2^Nat.log2_up q-q)->
 CompactRecords.parse(RecordCodec.records(map number ws))=Some lib->CompactScope.scoped_file lib=true->RadixInternKeys.valid k m rs->Forall2(RadixInternKeys.has rs)(map(RadixInternKeys.encode k)ts)rr->Forall2(RadixInternKeys.has rs)(map(fun z=>RadixInternKeys.encode k(fst z))(RadixSpanBank.sites 0 ts))ids->
 size(RadixMasterSocket.launch b q lib m rs rr bank)<=RadixMasterSpace.raw_cap b n->RadixChoiceIndex.valid k output->Permutation reqs(ParallelJudgments.requests lib)->Forall2(RadixFileDemands.issued(os lib)k rs)reqs jobs->
 exists d v,RAMPortTrace.path hp ht(place j(start q lib m rs rr bank jobs))d v(place incl(@RadixFinalPorts.flag b unit(CompactScope.check lib)(var tt))) /\d<=C*(n+1)/\v<=C*(n+1)*Nat.log2_up(n+2).
Proof. destruct(@RadixArchiveResidual.catalog b)as[D Space]. destruct(@RadixFinalFile.file b H incl hp ht (fun x=>pol(final x))final_hit natives D)as[K Exec];exists(K+4).
 intros ws lib m rs rr ids bank reqs jobs q n k ts output Width Ok Reg Contents Parse Scope V Roots Sites Cap DB Order Issued.
 assert(Equ:k=w q+5)by(unfold k;lia).
 destruct(@RadixSerialOrdinaryGeometry.file b ws lib m rs rr ids bank Width Ok Reg Contents Parse Scope V Roots Sites)as[Adm[_[_[_[Mass _]]]]].
 pose proof(@RadixAtlasFields.pin_bound _ _ Parse)as Pin;rewrite length_map in Pin.
 pose proof(@Space q lib m rs rr bank V Adm Pin Cap Mass)as Limit.
 pose proof(@Exec ws lib m rs rr ids bank reqs jobs(residual q lib m rs rr bank))as F;cbv zeta in F;fold q n in F;rewrite <-Equ in F.
 destruct(F Width Ok Reg Contents Parse Scope V Roots Sites DB Order Issued (RadixArchiveResidual.positive b q lib m rs rr bank)Limit)as[d[v[R[Dd Wv]]]].
 pose proof(@RadixMapped.mapped _ _ unit j (@RadixCompactRelease.pos b)hp(@RadixCompactRelease.table b)ht pol hit _ _ _ _ (@released q lib m rs rr bank jobs))as Start;rewrite ambient in Start.
 exists(4+d),(4+v);split;[eapply RAMPortTrace.link;[apply RadixBackendWire.physical,Start|exact R]|].
 assert(L:1<=Nat.log2_up(n+2))by(change(Nat.log2_up 2<=Nat.log2_up(n+2));apply Nat.log2_up_le_mono;lia).
 set(lg:=Nat.log2_up(n+2))in *;clear -Dd Wv L;clearbody n lg;split;[nia|replace((K+4)*(n+1)*lg)with(K*(n+1)*lg+4*(n+1)*lg)by nia;nia]. Qed.
End Release.
Print Assumptions released.
Print Assumptions run.
