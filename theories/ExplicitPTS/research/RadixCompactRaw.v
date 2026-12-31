From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetAdd NetVector PRAMNames Intervals CompactScope CompactRecords RecordCodec RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection RAMPortGraft Serial.
From PTSrk.ExplicitPTS.research Require RadixCompactPrepared RadixFinalGraft RadixVerdictFeed RadixSerial.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Lemma placed {L T:Set} b(j:RadixMasterFeed.label b->L)(m:RadixScatterNextMaster.symbol->L)(i:L->T) q lib tr rs rr t:
 place i(@RadixMasterCompile.compiled L b j m q lib tr rs rr t)=@RadixMasterCompile.compiled T b(fun s=>i(j s))(fun s=>i(m s))q lib tr rs rr t.
Proof. unfold RadixMasterCompile.compiled,RadixMasterCompile.continuation,RadixScatterNextInstalled.result;cbn [place rename map];rewrite !rename_twice;reflexivity. Qed.
(** Relate the two physical exits to the public serial decision. *)
Lemma file_answer c ws lib : 0<c ->
 Forall (fun w:list bool => length w=NetBits.width c (length ws)) ws ->
 RadixBackendScope.accepted false ws=true ->
 CompactRecords.parse (records (map number ws))=Some lib ->
 RadixSerial.decide false c (concat ws)=CompactScope.check lib.
Proof.
 intros C W OK Parse. rewrite RadixSerial.complete_word_stream by assumption.
 unfold RadixBackendScope.accepted,RadixBackendFrame.accepted_frame in OK.
 apply andb_true_iff in OK as [Ready _].
 apply andb_true_iff in Ready as [Aligned Frame].
 unfold RadixSerial.check_bank,RadixFile.check_words,RadixFile.from_words.
 cbn [RadixBackendScope.root_kind] in Frame.
 rewrite Aligned,Frame,Parse. apply RadixFile.check_file_agrees.
Qed.
Lemma scope_reject c ws : 0<c ->
 Forall (fun w:list bool => length w=NetBits.width c (length ws)) ws ->
 RadixBackendScope.accepted false ws=false ->
 RadixSerial.decide false c (concat ws)=false.
Proof.
 intros C W Bad. rewrite RadixSerial.complete_word_stream by assumption.
 destruct (RadixSerial.check_bank false (map number ws)) eqn:Checked;[|reflexivity].
 apply RadixSerial.check_bank_exact in Checked as [Aligned [g [file [Record Typed]]]].
 assert (Good: RadixBackendScope.accepted false ws=true).
 { apply RadixBackendScope.file_scope_exact. split;[exact Aligned|].
   eexists;split;[exact Record|apply CompactScope.encoded_scope]. }
 congruence.
Qed.
Lemma length_reject mode c bs : 2<=c ->
 (forall q,length bs<>Serial.bits c q)->RadixSerial.decide mode c bs=false.
Proof.
 intros C Bad. destruct (RadixSerial.decide mode c bs) eqn:E;[|reflexivity].
 apply RadixSerial.serial_decision in E as [ws [<- [W _]]];[|exact C].
 exfalso;apply (Bad (length ws)),length_uniform,W.
Qed.
Section Host.
Context {T:Set}(b:nat)(i:RadixParkHost.label b->T)(pos:T->bool)(tab:T->T->option(graph@{Set Set Set Set} T nat)).
Hypotheses(pol:forall x,pos(i x)=RadixParkHost.pos x)(hit:forall p n h,RadixParkRestart.table p n=Some h->tab(i p)(i n)=Some(place i h)).
Local Abbreviation h:=(fun x=>i(@RadixParkHost.old b x)).
Local Abbreviation idx:=(fun x=>@RadixParkHost.old b(@RadixFinalPorts.Old b x)).
Local Abbreviation j:=(fun x=>h(@RadixFinalPorts.source b x)).
Local Abbreviation m:=(fun x=>h(@RadixFinalPorts.master b x)).
Hypothesis master:forall p n,tab(m p)(m n)=option_map(place m)(RadixScatterNextMaster.table p n).
Lemma old_hit p n z:RadixFinalPorts.table p n=Some z->tab(h p)(h n)=Some(place h z).
Proof. intro F;pose proof(@hit _ _ _ (@RadixParkRestart.active b _ _ _ (@RadixParkHost.keeps b _ _ _ F)))as G;now rewrite place_twice in G. Qed.
Lemma source_hit p n z:RadixMasterFeed.table p n=Some z->tab(j p)(j n)=Some(place j z).
Proof. intro F;pose proof(@old_hit _ _ _ (@RadixFinalPorts.source_hit b _ _ _ F))as G;now rewrite place_twice in G. Qed.
Definition out:=rename h(@RadixFinalGraft.output b unit(var tt)).
Definition input bs:=graft j(fun _:unit=>out)(RadixMasterRaw.input b bs).
Definition false_:=place h(@RadixFinalPorts.flag b unit false(var tt)).
Definition rejected:=graft j(fun _:unit=>out)(RadixMasterRaw.reject b).
Lemma reject:RAMPortTrace.path pos tab rejected 1 1 false_.
Proof. assert(F:RadixBackendWire.path(@RadixFinalPorts.pos b)(@RadixFinalPorts.table b)(RadixFinalGraft.rejected b)1 1(@RadixFinalPorts.flag b unit false(var tt)))by(apply RadixBackendWire.one,RadixBackendWire.firing;reflexivity).
 apply RadixBackendWire.physical;apply (@RadixMapped.mapped _ _ unit h (@RadixFinalPorts.pos b) pos (@RadixFinalPorts.table b)tab(fun x=>pol(@RadixParkHost.old b x))old_hit _ _ _ _ F). Qed.
Definition outcome n ws(g:graph T unit):=let q:=length ws in let w:=NetBits.width(S b)q in let f:=5+w in
 if RadixBackendScope.accepted false ws then exists lib tr rs rr ids bank pt,
 CompactRecords.parse(records(map number ws))=Some lib /\scoped_file lib=true /\NetWords.regular(Nat.log2_up q)bank /\NetWords.words bank=map NetBits.stream ws++repeat NetWords.Blank(2^Nat.log2_up q-q) /\
 let ts:=RadixJointBounds.forest lib in RadixInternKeys.valid f tr rs /\Forall2(RadixInternKeys.has rs)(map(RadixInternKeys.encode f)ts)rr /\
 Forall2(RadixInternKeys.has rs)(map(fun z=>RadixInternKeys.encode f(fst z))(RadixSpanBank.sites 0 ts))ids /\size(RadixMasterSocket.launch b q lib tr rs rr bank)<=RadixMasterSpace.raw_cap b n /\
 RadixChoiceIndex.valid f(RadixChoicePresence.lookup f rs(RadixOperands.file_operands lib)) /\RadixBackendSyntax.represents pt(CompactRecords.library_node lib) /\RadixBackendSyntax.width_ok w pt /\
 g=graft i(fun _:unit=>out)(RadixBankRestart.output(@RadixParkRestart.backend b)pt bank(RadixCompactPrepared.resume b q lib tr rs rr bank)) else g=false_.
Definition budget:=RadixMasterCompile.charge b+(24*1000)*(b+6)+1.
Theorem raw bs:exists g d v,RAMPortTrace.path pos tab(input bs)d v g /\
 ((exists ws,concat ws=bs /\Forall(fun x:list bool=>length x=NetBits.width(S b)(length ws))ws /\outcome(length bs)ws g) \/ ((forall q,length bs<>Serial.bits(S b)q) /\g=false_)) /\
 d<=budget*(length bs+2) /\v<=budget*(length bs+2)*Nat.log2_up(length bs+2).
Proof. assert(J:forall x,pos(j x)=RadixMasterFeed.pos x)by(intro x;rewrite pol;apply RadixMasterPorts.pol).
 assert(M:forall x,pos(m x)=RadixScatterNextMaster.positive x)by(intro x;rewrite pol;reflexivity).
 destruct(@RadixFinalGraft.raw T b j m pos tab J source_hit M master(fun _=>eq_refl)out bs)as[g[d[v[P[C[D V]]]]]].
 assert(Log:1<=Nat.log2_up(length bs+2))by(change(Nat.log2_up 2<=Nat.log2_up(length bs+2));apply Nat.log2_up_le_mono;lia).
 destruct C as[[ws[Text[Width OK]]]|[Bad G]].
 - unfold RadixFinalGraft.legal in OK;set(q:=length ws)in *;destruct(RadixBackendScope.accepted false ws)eqn:E.
   + destruct OK as(lib&tr&rs&rr&ids&t&Pr&Sc&Reg&Words&Valid&Roots&Names&Mass&->).
     destruct(@RadixCompactPrepared.parsed b ws lib tr rs rr ids t Width E Reg Words Pr Sc Valid Roots Names)as(pt&a&Rep&Fit&Db&Run&Cost).
     pose proof(@RadixPortUnion.grafted _ _ unit unit i(fun _:unit=>out)(@RadixParkHost.pos b)pos (@RadixParkRestart.table b)tab pol hit _ _ _ _ Run)as R.
     unfold graft at 1 in R;rewrite !placed in R.
     eexists;exists(d+a),(v+a);split;[eapply RAMPortTrace.link;[exact P|apply RadixBackendWire.physical;exact R]|split].
     * left;exists ws;split;[exact Text|split;[exact Width|unfold outcome;fold q;rewrite E;exists lib,tr,rs,rr,ids,t,pt;repeat first[assumption|split];reflexivity]].
     * assert(N:length bs=Serial.bits(S b)q)by(rewrite <-Text;apply length_uniform,Width).
       pose proof(@RadixVerdictFeed.work_per_stream b q)as Max;rewrite <-N in Max;fold q in Cost;unfold budget;nia.
   + subst g;exists false_,(d+1),(v+1);split;[eapply RAMPortTrace.link;[exact P|apply reject]|split;[left;exists ws;split;[exact Text|split;[exact Width|unfold outcome;now rewrite E]]|unfold budget;nia]].
 - subst g;exists false_,(d+1),(v+1);split;[eapply RAMPortTrace.link;[exact P|apply reject]|split;[right;auto|unfold budget;nia]]. Qed.
End Host.
Print Assumptions raw.
