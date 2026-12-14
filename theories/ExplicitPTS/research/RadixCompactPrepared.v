From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetAdd NetVector PRAMNames Intervals CompactScope CompactRecords RecordCodec RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection.
From PTSrk.ExplicitPTS.research Require RadixParkSource RadixParkRestart RadixMapped.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Section File.
Variable b:nat.
Local Abbreviation T:=(RadixParkHost.label b).
Local Abbreviation park:=(@RadixParkHost.park b).
Local Abbreviation i:=(fun x=>@RadixParkHost.old b(@RadixFinalPorts.Old b x)).
Local Abbreviation src:=(@RadixIndexHost.source b).
Local Abbreviation back:=(@RadixParkRestart.backend b).
Local Abbreviation pos:=(@RadixParkHost.pos b).
Local Abbreviation rules:=(@RadixParkRestart.table b).
Local Abbreviation st q lib m rs rr bank:=(RadixParkSource.source(RadixParkSource.data b q lib m rs rr bank)).
Lemma bank_field q lib m rs rr t:RadixParkOpen.bank(st q lib m rs rr t)=rename back(@RadixBackendRelocate.source unit t).
Proof. change(rename i(rename src(rename(@RadixMasterFeed.Front b)(RadixSerialCatalogBank.sub(RadixPoolRaw.bank t))))=rename back(@RadixBackendRelocate.source unit t));unfold RadixSerialCatalogBank.sub,RadixPoolRaw.bank;rewrite !rename_twice;reflexivity. Qed.
Lemma idx_hit p n g:RadixIndexHost.table p n=Some g->rules(i p)(i n)=Some(place i g).
Proof. intro E;assert(F:RadixFinalPorts.table(@RadixFinalPorts.Old b p)(@RadixFinalPorts.Old b n)=Some(place(@RadixFinalPorts.Old b)g))by(now rewrite RadixFinalPorts.keep,E).
 pose proof(@RadixParkHost.keeps b _ _ _ F)as H;rewrite place_twice in H;now apply RadixParkRestart.active. Qed.
Definition tail {A:Set}(g:graph T A):=match g in graph _ X return list(term T X)with equation(node _ (_::rest))_=>rest|_=>[]end.
Definition resume q lib m rs rr t:=@RadixParkRestart.c b unit RadixParkPorts.Continue(tail(RadixParkSource.exposed b q lib m rs rr t)).
Theorem parsed ws lib m rs rr ids t:let q:=length ws in let w:=NetBits.width(S b)q in let f:=5+w in let ts:=RadixJointBounds.forest lib in
 Forall(fun x:list bool=>length x=w)ws->RadixBackendScope.accepted false ws=true->NetWords.regular(Nat.log2_up q)t->NetWords.words t=map NetBits.stream ws++repeat NetWords.Blank(2^Nat.log2_up q-q)->
 CompactRecords.parse(records(map number ws))=Some lib->scoped_file lib=true->RadixInternKeys.valid f m rs->
 Forall2(RadixInternKeys.has rs)(map(RadixInternKeys.encode f)ts)rr->Forall2(RadixInternKeys.has rs)(map(fun z=>RadixInternKeys.encode f(fst z))(RadixSpanBank.sites 0 ts))ids->
 exists pt d,RadixBackendSyntax.represents pt(CompactRecords.library_node lib) /\RadixBackendSyntax.width_ok w pt /\RadixChoiceIndex.valid f(RadixChoicePresence.lookup f rs(RadixOperands.file_operands lib)) /\
 RadixBackendWire.path pos rules(place i(@RadixMasterCompile.compiled (RadixIndexHost.label b)b src (@RadixIndexHost.master b)q lib m rs rr t))d d(RadixBankRestart.output back pt t(resume q lib m rs rr t)) /\d<=800*(q+1)*f.
Proof. intros q w f ts W OK R B Parse Scope V Roots Names;set(mark:=RadixClassGroups.name f rs AdaptiveMarker.marker).
 destruct(@RadixIndexSerial.connected b ws lib m rs rr ids t W OK R B Parse Scope V Roots Names)as[a[Index[Dbs AC]]].
 pose proof(@RadixMapped.mapped _ _ unit i (@RadixIndexHost.pos b) pos (@RadixIndexHost.table b)rules (fun _=>eq_refl)idx_hit _ _ _ _ Index)as P.
 pose proof(@RadixParkSource.unseal b q lib m rs rr t)as Un.
 assert(U:RadixBackendWire.path pos rules(place i(RadixIndexSerial.indexed b q lib m rs rr t))(8+2*length mark)(8+2*length mark)(RadixParkSource.exposed b q lib m rs rr t)).
 { exact(@RadixMapped.extended _ _ pos (@RadixParkHost.table b)rules (@RadixParkRestart.active b) _ _ _ _ Un). }
 pose proof(@RadixParkRestart.parsed b w ws lib t)as Start.
 unfold RadixParkSource.exposed,RadixParkOpen.opened in U;cbv zeta in U;rewrite bank_field in U;cbn [RadixParkOpen.c] in U.
 lazymatch type of U with RadixBackendWire.path _ _ _ _ _ (equation (_ [_;?marks;?org;?positions;?pool;?past;?front;?saved]) _) =>
   destruct(Start marks org positions pool past front saved (@RadixMasterRaw.width_fits b q) W R B OK Parse)as[pt[d[Rep[Fit[Go DC]]]]]end.
 exists pt,(a+(8+2*length mark+d));split;[exact Rep|split;[exact Fit|split;[exact Dbs|split]]].
 - eapply RadixBackendWire.link;[exact P|];eapply RadixBackendWire.link;[exact U|exact Go].
 - assert(M:In AdaptiveMarker.marker ts)by(unfold ts,RadixJointBounds.forest;apply in_or_app;right;apply in_or_app;right;now left).
   pose proof(@RadixCatalogGeometry.known_names f m rs ts rr V Roots)as All;assert(L:length mark=f)by(apply(@RadixInternTree.id_length f m rs (RadixInternKeys.encode f AdaptiveMarker.marker) mark);[exact V|apply(proj1(Forall_forall _ _)All _ M)]).
   fold q f in AC;rewrite L;unfold f;nia. Qed.
End File.
Print Assumptions parsed.
