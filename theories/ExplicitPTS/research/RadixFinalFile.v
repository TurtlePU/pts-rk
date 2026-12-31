From Stdlib Require Import Arith.PeanoNat Lists.List Sorting.Permutation Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetALU NetAdd NetVector Serial CompactScope CompactRecords RecordCodec CompactMachine RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection RAMPortGraft.
From PTSrk.ExplicitPTS.research Require RadixFinalRun RadixFileRows RadixSerialOrdinaryGeometry RadixPortUnion.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Lemma same_pairs xs:map RadixResolveCorrect.pair xs=map RadixVerdictJoin.pair_roots xs.
Proof. apply map_ext;intros[[l|i l][r|j r]];reflexivity. Qed.
Section File.
Variable b:nat.
Local Abbreviation T:=(RadixFinalPorts.label b).
Local Abbreviation rr_:=(@RadixFinalPorts.resolve b).
Local Abbreviation pub:=(@RadixFinalPorts.native b).
Context {H:Set}(incl:T->H)(hp:H->bool)(ht:H->H->option(graph@{Set Set Set Set} H nat)).
Hypotheses (polar:forall x,hp(incl x)=RadixFinalPorts.pos x)
 (hit:forall x y g,RadixFinalPorts.table x y=Some g->ht(incl x)(incl y)=Some(place incl g)).
Local Abbreviation path:=(RAMPortTrace.path hp ht).
Local Abbreviation r:=(fun x=>incl(rr_ x)).
Local Abbreviation native:=(fun x=>incl(pub x)).
Hypothesis natives:forall x y,ht(native x)(native y)=option_map(place native)(RadixLevelHost.table x y).
Lemma resolver_rc p n g:RadixResolvePorts.table p n=Some g->RadixFinalPorts.table(rr_ p)(rr_ n)=Some(place rr_ g).
Proof. intro Src;assert(K:RadixIndexSocket.table(RadixIndexSocket.K p)(RadixIndexSocket.K n)=Some(place RadixIndexSocket.K g))by(rewrite RadixIndexSocket.original,Src;reflexivity).
 pose proof(@RadixIndexHost.socket_hit b _ _ _ K)as Y;rewrite place_twice in Y;unfold RadixFinalPorts.resolve;rewrite RadixFinalPorts.keep;
 etransitivity;[exact(f_equal(option_map(@place _ _ (@RadixFinalPorts.Old b) nat))Y)|cbn[option_map];now rewrite place_twice]. Qed.
Lemma resolver_hit p n g:RadixResolvePorts.table p n=Some g->ht(r p)(r n)=Some(place r g).
Proof. intro Src;pose proof(@hit _ _ _ (@resolver_rc _ _ _ Src))as X;now rewrite place_twice in X. Qed.
Definition entry q lib m rs rr bank jobs residual:=let w:=NetBits.width(S b)q in let f:=w+5 in let os:=RadixOperands.file_operands lib in
 let db:=RadixChoicePresence.lookup f rs os in let marker:=RadixClassGroups.name f rs AdaptiveMarker.marker in
 graft r(fun _:unit=>rename incl(@RadixFinalRun.socket b q lib m rs rr bank residual))
 (RadixFileRows.entry f jobs(fst db)(snd db)marker(var tt)).
Theorem file D:exists C,forall ws lib m rs rr ids bank reqs jobs residual,
 let q:=length ws in let w:=NetBits.width(S b)q in let f:=w+5 in let n:=Serial.bits(S b)q in let ts:=RadixJointBounds.forest lib in let os:=RadixOperands.file_operands lib in
 let db:=RadixChoicePresence.lookup f rs os in let marker:=RadixClassGroups.name f rs AdaptiveMarker.marker in
 Forall(fun x:list bool=>length x=w)ws->RadixBackendScope.accepted false ws=true->
 NetWords.regular(Nat.log2_up q)bank->NetWords.words bank=map NetBits.stream ws++repeat NetWords.Blank(2^Nat.log2_up q-q)->
 CompactRecords.parse(RecordCodec.records(map number ws))=Some lib->CompactScope.scoped_file lib=true->RadixInternKeys.valid f m rs->
 Forall2(RadixInternKeys.has rs)(map(RadixInternKeys.encode f)ts)rr->
 Forall2(RadixInternKeys.has rs)(map(fun z=>RadixInternKeys.encode f(fst z))(RadixSpanBank.sites 0 ts))ids->
 RadixChoiceIndex.valid f db->Permutation reqs(ParallelJudgments.requests lib)->Forall2(RadixFileDemands.issued os f rs)reqs jobs->
 RadixPositiveErase.owned(@RadixFinalPorts.pos b)(@RadixFinalPorts.aux b)4 residual=true->
 @RadixFinalMeet.mass b unit f(fst db)(snd db)marker residual<=D*(n+1)->
 exists d v,path(entry q lib m rs rr bank jobs residual)d v(place incl(@RadixFinalPorts.flag b unit(CompactScope.check lib)(var tt))) /\d<=C*(n+1) /\v<=C*(n+1)*Nat.log2_up(n+2).
Proof. destruct(@RadixFinalRun.run b H incl hp ht polar hit natives)as[K Exec].
 set(M:=24*1000*(b+6));exists(K+2*D+M);intros ws lib m rs rr ids bank reqs jobs residual q w f n ts os db marker Width OK Reg Contents Parse Scope Valid Roots All DB Perm Iss Own Mass.
 assert(F:f=S(S(S(S(S w)))))by(unfold f;lia).
 destruct(@RadixSerialOrdinaryGeometry.file b ws lib m rs rr ids bank Width OK Reg Contents Parse Scope ltac:(rewrite F in Valid;exact Valid) ltac:(rewrite F in Roots;exact Roots) ltac:(rewrite F in All;exact All))as[Adm[Safe[Room _]]].
 fold q w in Adm,Safe,Room;rewrite <-F in Adm,Safe,Room;fold ts os in Adm,Safe,Room.
 assert(Cert:forall z,In z(RadixFileDemands.all_roots ts)->RadixChoiceGeometry.shown f rs z /\RadixChoiceGeometry.safe f z).
 { eapply (@RadixFileDemands.subtree_cert f m rs ts ids);[exact Valid|exact All|]. eapply Forall_impl;[|exact Safe]. intros z Hz;exact (proj2 Hz). }
 assert(Q:q<2^w)by(apply RadixMasterRaw.width_fits).
 assert(Space:6*S q<2^f)by(unfold f;rewrite Nat.pow_add_r;change(2^5)with 32;lia).
 pose proof(@RadixAtlasFields.pin_bound _ _ Parse)as Pin;pose proof(@RadixFileRows.requests_fit _ _ Parse)as Cost;rewrite length_map in Pin,Cost;fold os q in Pin,Cost.
 destruct(@RadixFileRows.resolve f m rs lib (RadixCapacity.cap(RadixCatalog.operands_size os))q(S b)unit reqs jobs(var tt)
 Valid Adm Room Pin Scope Cert Space Cost DB Perm Iss)as[xs[d[P[Same[Good[Raw[N Rate]]]]]]].
 set(next:=@RadixFinalRun.socket b q lib m rs rr bank residual).
 pose proof(@RadixPortUnion.grafted _ _ _ _ r (fun _:unit=>rename incl next) RadixResolvePorts.pos hp RadixResolvePorts.table ht
 ltac:(intro x;exact(eq_trans(polar(rr_ x))(@RadixIndexHost.polarity b x)))resolver_hit _ _ _ _ P)as Trace.
 rewrite RadixFinalRun.settled in Trace.
 assert(Values:Forall(fun x=>x<2^w)(map number ws))by(rewrite Forall_map;eapply Forall_impl;[|exact Width];intros x L;rewrite <-L;apply NetALU.word_range).
 rewrite same_pairs in Good,Same;fold db marker in Good,Raw,N,Trace;fold f q in Good,Raw,N.
 pose proof(@Exec (map number ws)lib m rs rr bank xs(fst db)(snd db)marker residual(D*(n+1))Parse)as GO.
 cbv zeta in GO;rewrite length_map in GO;fold q w f n in GO;destruct(GO Values N Raw Good Own Mass)as[e[v[V[E W]]]].
 assert(Bool:RadixFinalRun.agreed lib xs=CompactScope.check lib)by(exact Same).
 exists(d+e),(d+v);split;[rewrite <-Bool;eapply RAMPortTrace.link;[apply RadixBackendWire.physical,Trace|exact V]|].
 pose proof(@RadixVerdictFeed.work_per_stream b q)as Max;fold n w M in Max.
 assert(Scan:d<=2000*(q+1)*(w+5))by(unfold f in Rate;nia).
 assert(Log:1<=Nat.log2_up(n+2))by(change(Nat.log2_up 2<=Nat.log2_up(n+2));apply Nat.log2_up_le_mono;lia).
 assert(X:d<=M*(n+1))by(eapply Nat.le_trans;[exact Scan|exact Max]).
 set(lg:=Nat.log2_up(n+2))in *;clear -X E W Log;clearbody n M lg.
 assert(Extra:2*(D*(n+1))+M*(n+1)<=(2*(D*(n+1))+M*(n+1))*lg).
 { rewrite <-Nat.mul_1_r at 1;now apply Nat.mul_le_mono_l. }
 split.
 - replace((K+2*D+M)*(n+1))with(K*(n+1)+2*(D*(n+1))+M*(n+1))by nia;lia.
 - replace((K+2*D+M)*(n+1)*lg)with(K*(n+1)*lg+(2*(D*(n+1))+M*(n+1))*lg)by nia;lia. Qed.
End File.
Print Assumptions file.
