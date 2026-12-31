From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetAdd NetVector PRAMPortData CompactRecords CompactScope RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection RAMPortGraft RecordCodec Serial.
From PTSrk.ExplicitPTS.research Require RadixCompactWidth RadixCompactRaw.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Section Banks.
Variable b:nat.
Local Abbreviation T:=(RadixCompactWidthHost.label b).
Local Abbreviation embed:=(@RadixCompactWidthHost.base b).
Local Abbreviation p:=(@RadixCompactWidthHost.pos b).
Local Abbreviation rules:=(@RadixCompactWidthHost.table b).
Local Abbreviation out:=(@RadixCompactRaw.out T b embed).
Definition socket q lib m rs rr bank:=sub_term(fun _:unit=>out)(rename embed(RadixCompactPrepared.resume b q lib m rs rr bank)).
Lemma saved q lib m rs rr bank:exists a d e f g j k,socket q lib m rs rr bank=node(@RadixCompactWidthHost.next b)[a;d;e;f;g;j;k].
Proof. do 7 eexists;reflexivity. Qed.
Lemma ground_bank bank:sub_term(fun _:unit=>out)(rename(@RadixCompactWidth.left b)(@RadixBackendRelocate.source unit bank))=rename(@RadixCompactWidth.left b)(RadixBackendRelocate.source bank).
Proof. unfold RadixBackendRelocate.source;induction bank;cbn [datum sub_term rename map];rewrite ?IHbank,?IHbank1,?IHbank2,?IHbank3;reflexivity. Qed.
Lemma opened q lib a m rs rr bank:
 RadixBackendWire.path p rules(graft embed(fun _:unit=>out)(RadixBankRestart.output(@RadixParkRestart.backend b)(RadixOperandForest.drawing a)bank(RadixCompactPrepared.resume b q lib m rs rr bank)))1 1
 (@RadixCompactWidth.initial b unit a bank(socket q lib m rs rr bank)).
Proof.
 unfold graft,RadixBankRestart.output,RadixCompactWidth.initial;cbn[place sub_graph rename sub_term map];rewrite !rename_twice,RadixOperandShare.ground;fold(@RadixCompactWidth.left b);rewrite ground_bank;apply RadixCompactWidthHost.launch. Qed.
(** All fields below are readbacks of the reached interaction net.  The
    initial net contains only the serial input and the fixed controller. *)
Definition accepted n ws(g:graph T unit):=let q:=length ws in let w:=NetBits.width(S b)q in let f:=5+w in
 exists lib m rs rr ids bank a m' rs' rr' ids' raw next,
 let input_trees:=RadixJointBounds.forest lib in let ordinary:=RadixOrdinaryNames.trees lib a in
 CompactRecords.parse(records(map number ws))=Some lib /\scoped_file lib=true /\NetWords.regular(Nat.log2_up q)bank /\NetWords.words bank=map NetBits.stream ws++repeat NetWords.Blank(2^Nat.log2_up q-q) /\
 RadixInternKeys.valid f m rs /\Forall2(RadixInternKeys.has rs)(map(RadixInternKeys.encode f)input_trees)rr /\
 Forall2(RadixInternKeys.has rs)(map(fun z=>RadixInternKeys.encode f(fst z))(RadixSpanBank.sites 0 input_trees))ids /\size(RadixMasterSocket.launch b q lib m rs rr bank)<=RadixMasterSpace.raw_cap b n /\
 RadixChoiceIndex.valid f(RadixChoicePresence.lookup f rs(RadixOperands.file_operands lib)) /\RadixOperandForest.logical a=library_node lib /\RadixBackendSyntax.width_ok w(@RadixOperandForest.drawing unit a) /\
 RadixInternKeys.valid f m' rs' /\Forall2(RadixInternKeys.has rs')(map(RadixInternKeys.encode f)ordinary)rr' /\
 RadixOrdinaryLookup.faithful ordinary f rs' ids' /\RadixOrdinaryLookup.exact_names ordinary ids' /\RadixRAMBuild.registered f(RadixOrdinaryRecords.bank f ordinary)raw /\
 length next=f /\number next=length(RadixOrdinaryRecords.bank f ordinary) /\
 size(RadixOrdinaryRawBackend.result (3+w) false a lib m' rs' rr'(RadixRAMTreeNames.marks 0)(RadixRAMTreeNames.input_bank bank)(var tt)raw next)<=20000*(q+1)*f /\g=@RadixCompactWidth.result b unit(3+w)a lib bank m' rs' rr' raw next(socket q lib m rs rr bank).
Definition input:=@RadixCompactRaw.input T b embed.
Definition rejected:=@RadixCompactRaw.false_ T b embed.
Definition budget:=RadixCompactRaw.budget b+(24*1000)*(b+6)+1.
Theorem serial bs:exists g d v,RAMPortTrace.path p rules(input bs)d v g /\
 ((exists ws,concat ws=bs /\Forall(fun x:list bool=>length x=NetBits.width(S b)(length ws))ws /\
   if RadixBackendScope.accepted false ws then accepted(length bs)ws g else g=rejected)
  \/ ((forall q,length bs<>Serial.bits(S b)q) /\g=rejected)) /\d<=budget*(length bs+2) /\v<=budget*(length bs+2)*Nat.log2_up(length bs+2).
Proof.
 destruct(@RadixCompactRaw.raw T b embed p rules(fun _=>eq_refl)(@RadixCompactWidthHost.base_hit b)(@RadixCompactWidthHost.master_table b)bs)as(g&d&v&Path&Outcome&Depth&Work).
 assert(Log:1<=Nat.log2_up(length bs+2))by(change(Nat.log2_up 2<=Nat.log2_up(length bs+2));apply Nat.log2_up_le_mono;lia).
 destruct Outcome as[[ws[Text[Width OK]]]|[Bad G]].
 - unfold RadixCompactRaw.outcome in OK;set(q:=length ws)in *;set(w:=NetBits.width(S b)q)in *;destruct(RadixBackendScope.accepted false ws)eqn:Good.
   + destruct OK as(lib&m&rs&rr&ids&bank&pt&Parse&Scope&Reg&Words&Val&Roots&Positions&Mass&Db&Rep&Fit&->).
     destruct(RadixOperandForest.complete Rep)as[a[-> Eq]];symmetry in Eq.
     destruct(@RadixCompactWidth.prepared b unit w ws lib a bank(socket q lib m rs rr bank)(@RadixMasterRaw.width_fits b q)Parse Scope Eq Fit)
       as(m'&rs'&rr'&ids'&raw&next&z&V'&R'&F'&N'&S'&L'&B'&Last&Cost&Storage).
     specialize(Storage Width Reg Words).
     eexists;exists(d+(1+z)),(v+(1+z));split.
     * eapply RAMPortTrace.link;[exact Path|apply RadixBackendWire.physical;eapply RadixBackendWire.link;[apply opened|exact Last]].
     * split;[left;exists ws;split;[exact Text|split;[exact Width|rewrite Good;unfold accepted;fold q w;exists lib,m,rs,rr,ids,bank,a,m',rs',rr',ids',raw,next;repeat first[assumption|split];reflexivity]]|].
       assert(N:length bs=Serial.bits(S b)q)by(rewrite <-Text;apply length_uniform,Width).
       pose proof(@RadixVerdictFeed.work_per_stream b q)as Max;rewrite <-N in Max;fold q w in Max,Cost;unfold budget;nia.
   + exists g,d,v;split;[exact Path|split;[left;exists ws;split;[exact Text|split;[exact Width|now rewrite Good]]|unfold budget;nia]].
 - exists g,d,v;split;[exact Path|split;[right;auto|unfold budget;nia]]. Qed.
End Banks.
Print Assumptions serial.
