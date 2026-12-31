From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetAdd NetVector PRAMNames Intervals CompactScope CompactRecords RecordCodec RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection Serial.
From PTSrk.ExplicitPTS.research Require RadixIndexSerial RadixMasterSpace RadixVerdictFeed.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Section Serial.
Variable b:nat.
Local Abbreviation T:=(RadixIndexHost.label b).
Local Abbreviation j:=(@RadixIndexHost.source b).
Local Abbreviation i:=(@RadixIndexHost.master b).
Local Abbreviation pos:=(@RadixIndexHost.pos b).
Local Abbreviation table:=(@RadixIndexHost.table b).
Definition classified n ws(g:graph T unit):=let q:=length ws in let f:=5+NetBits.width(S b)q in
 if RadixBackendScope.accepted false ws then exists lib m rs rr ids bank,
 CompactRecords.parse(records(map number ws))=Some lib /\scoped_file lib=true /\
 NetWords.regular(Nat.log2_up q)bank /\NetWords.words bank=map NetBits.stream ws++repeat NetWords.Blank(2^Nat.log2_up q-q) /\
 let ts:=RadixJointBounds.forest lib in RadixInternKeys.valid f m rs /\
 Forall2(RadixInternKeys.has rs)(map(RadixInternKeys.encode f)ts)rr /\Forall2(RadixInternKeys.has rs)(map(fun z=>RadixInternKeys.encode f(fst z))(RadixSpanBank.sites 0 ts))ids /\
 RadixChoiceIndex.valid f(RadixChoicePresence.lookup f rs(RadixOperands.file_operands lib)) /\size(RadixMasterSocket.launch b q lib m rs rr bank)<=RadixMasterSpace.raw_cap b n /\g=RadixIndexSerial.indexed b q lib m rs rr bank
 else g=place j(RadixMasterRaw.reject b).
Definition budget:=(RadixMasterCompile.charge b+(24*1000)*(b+6)).
Theorem serial bs:exists g d v,RAMPortTrace.path pos table(place j(RadixMasterRaw.input b bs))d v g /\
 ((exists ws,concat ws=bs /\Forall(fun x:list bool=>length x=NetBits.width(S b)(length ws))ws /\classified(length bs)ws g) \/
 ((forall q,length bs<>Serial.bits(S b)q) /\g=place j(RadixMasterRaw.reject b))) /\d<=budget*(length bs+2) /\v<=budget*(length bs+2)*Nat.log2_up(length bs+2).
Proof. assert(J:forall x,pos(j x)=RadixMasterFeed.pos x)by(apply RadixMasterPorts.pol).
 destruct(@RadixMasterSpace.raw_with_size T b j i pos table J (@RadixIndexHost.source_hit b)(fun _=>eq_refl)(@RadixIndexHost.master_table b)(fun _=>eq_refl)bs)as[g[d[v[P[C[D V]]]]]].
 assert(Lo:1<=Nat.log2_up(length bs+2))by(change(Nat.log2_up 2<=Nat.log2_up(length bs+2));apply Nat.log2_up_le_mono;lia).
 destruct C as[[ws[Text[Width OK]]]|[Bad G]].
 - unfold RadixMasterSpace.legal in OK;set(q:=length ws)in *;destruct(RadixBackendScope.accepted false ws)eqn:E.
   + destruct OK as[lib[m[rs[rr[ids[t[A[B[C[Map[Good[Ord[Names[Size ->]]]]]]]]]]]]]].
     destruct(@RadixIndexSerial.connected b ws lib m rs rr ids t Width E C Map A B Good Ord Names)as[a[Read[Db Cost]]].
     exists(RadixIndexSerial.indexed b q lib m rs rr t),(d+a),(v+a);split;[eapply RAMPortTrace.link;[exact P|apply RadixBackendWire.physical;exact Read]|split].
     * left;exists ws;split;[exact Text|split;[exact Width|unfold classified;fold q;rewrite E;exists lib,m,rs,rr,ids,t;repeat first[assumption|split];reflexivity]].
     * assert(N:length bs=Serial.bits(S b)q)by(rewrite <-Text;apply length_uniform,Width).
       pose proof(@RadixVerdictFeed.work_per_stream b q)as Max;rewrite <-N in Max;fold q in Cost;unfold budget;nia.
   + exists g,d,v;split;[exact P|split;[left;exists ws;split;[exact Text|split;[exact Width|unfold classified;fold q;now rewrite E]]|unfold budget;nia]].
 - exists g,d,v;split;[exact P|split;[right;auto|unfold budget;nia]]. Qed.
End Serial.
Print Assumptions serial.
