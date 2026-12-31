From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetAdd NetVector PRAMPortData CompactRecords CompactScope RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection RAMPortGraft RecordCodec Serial.
From PTSrk.ExplicitPTS.research Require RadixCompactBoot RadixCompactRate.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Section Events.
Variable b:nat.
Local Abbreviation T:=(@RadixCompactMachine.label b).
Local Abbreviation width:=(@RadixCompactMachine.width b).
Local Abbreviation pos:=(@RadixCompactMachine.pos b).
Local Abbreviation table:=(@RadixCompactMachine.table b).
Definition input:=@RadixCompactInstalledBanks.input T b width.
Definition rejected:=@RadixCompactInstalledBanks.rejected T b width.
Definition events n ws(g:graph T unit):=let q:=length ws in let w:=NetBits.width(S b)q in let f:=5+w in
 exists lib m rs rr ids bank a m' rs' rr' ids' raw next packet,
 let joint:=RadixJointBounds.forest lib in let ordinary:=RadixOrdinaryNames.trees lib a in
 CompactRecords.parse(records(map number ws))=Some lib /\scoped_file lib=true /\NetWords.regular(Nat.log2_up q)bank /\NetWords.words bank=map NetBits.stream ws++repeat NetWords.Blank(2^Nat.log2_up q-q) /\
 RadixInternKeys.valid f m rs /\Forall2(RadixInternKeys.has rs)(map(RadixInternKeys.encode f)joint)rr /\
 Forall2(RadixInternKeys.has rs)(map(fun z=>RadixInternKeys.encode f(fst z))(RadixSpanBank.sites 0 joint))ids /\size(RadixMasterSocket.launch b q lib m rs rr bank)<=RadixMasterSpace.raw_cap b n /\
 RadixChoiceIndex.valid f(RadixChoicePresence.lookup f rs(RadixOperands.file_operands lib)) /\RadixOperandForest.logical a=library_node lib /\RadixBackendSyntax.width_ok w(@RadixOperandForest.drawing unit a) /\
 RadixInternKeys.valid f m' rs' /\Forall2(RadixInternKeys.has rs')(map(RadixInternKeys.encode f)ordinary)rr' /\RadixOrdinaryLookup.faithful ordinary f rs' ids' /\RadixOrdinaryLookup.exact_names ordinary ids' /\
 RadixRAMBuild.registered f(RadixOrdinaryRecords.bank f ordinary)raw /\length next=f /\number next=length(RadixOrdinaryRecords.bank f ordinary) /\
 size(RadixCompactEntryFields.bank (3+w)a lib bank m' rs' rr' raw next)<=20000*(q+1)*f /\
 RadixCompactIntake.measured w ws bank packet /\g=@RadixCompactBoot.mounted b q lib a bank m rs rr raw rs' packet.
Definition budget:=RadixCompactBanks.budget b+((45*1000)*RadixCompactRate.field_rate b+6).
Lemma charges q w s d c n:(q+1)*(w+5)<=c*(n+2)->s<=20000*(q+1)*(5+w)->d<=2125*(q+1)*(w+1)+2*s+6->d<=((45*1000)*c+6)*(n+2).
Proof. intros F S D;replace(5+w)with(w+5)in S by lia;rewrite <-!Nat.mul_assoc in S,D.
 assert(Small:(q+1)*(w+1)<=(q+1)*(w+5))by(apply Nat.mul_le_mono_l;lia).
 set(u:=(q+1)*(w+5))in *;set(v:=(q+1)*(w+1))in *.
 assert(S':s<=(20*1000)*u)by exact S. clear S.
 assert(Z:d<=(45*1000)*u+6).
 { eapply Nat.le_trans;[exact D|];apply Nat.add_le_mono_r;
   eapply Nat.le_trans with(m:=2125*u+2*((20*1000)*u));[apply Nat.add_le_mono;[apply Nat.mul_le_mono_l,Small|apply Nat.mul_le_mono_l,S']|].
   rewrite Nat.mul_assoc,<-Nat.mul_add_distr_r;apply Nat.mul_le_mono_r,Nat.leb_le;vm_compute;reflexivity. }
 eapply Nat.le_trans;[exact Z|];rewrite (Nat.mul_add_distr_r ((45*1000)*c) 6 (n+2)),<-(Nat.mul_assoc (45*1000) c (n+2));apply Nat.add_le_mono;[apply Nat.mul_le_mono_l,F|lia]. Qed.
Lemma add_cost d v step initial extra n t:
  1<=t->d<=initial*n->v<=initial*n*t->step<=extra*n->
  d+step<=(initial+extra)*n /\v+step<=(initial+extra)*n*t.
Proof. intros Log D V S.
 assert(P:step<=extra*n*t).
 { eapply Nat.le_trans;[exact S|].
   rewrite <-(Nat.mul_1_r (extra*n)) at 1;apply Nat.mul_le_mono_l,Log. }
 rewrite !Nat.mul_add_distr_r;lia. Qed.
Lemma extend_cost d v initial extra n t:
  d<=initial*n->v<=initial*n*t->d<=(initial+extra)*n /\v<=(initial+extra)*n*t.
Proof. intros D V;rewrite !Nat.mul_add_distr_r;lia. Qed.
Theorem serial bs:exists g d v,RAMPortTrace.path pos table(input bs)d v g /\
 ((exists ws,concat ws=bs /\Forall(fun x:list bool=>length x=NetBits.width(S b)(length ws))ws /\ if RadixBackendScope.accepted false ws then events(length bs)ws g else g=rejected)
 \/((forall q,length bs<>Serial.bits(S b)q)/\g=rejected)) /\ d<=budget*(length bs+2) /\v<=budget*(length bs+2)*Nat.log2_up(length bs+2).
Proof. destruct(@RadixCompactInstalledBanks.serial T b width pos table(fun _=>eq_refl)(@RadixCompactMachine.width_hit b)(@RadixCompactMachine.master_table b)bs)as(g&d&v&Path&Outcome&Depth&Work).
 assert(Log:1<=Nat.log2_up(length bs+2))by(change(Nat.log2_up 2<=Nat.log2_up(length bs+2));apply Nat.log2_up_le_mono;lia).
 destruct Outcome as[[ws[Text[W Fit]]]|[Bad G]].
 - set(q:=length ws)in *;set(w:=NetBits.width(S b)q)in *;destruct(RadixBackendScope.accepted false ws)eqn:Good.
   + destruct Fit as[z[Data ->]];destruct Data as(lib&m&rs&rr&ids&bank&a&m'&rs'&rr'&ids'&db&next&Parse&Scope&Reg&Words&Val&Roots&Positions&Mass&Dirs&Logic&Fits&V'&R'&F'&N'&S'&L'&B'&Storage&->).
     destruct(@RadixCompactBoot.ready b ws lib a bank m' rs' rr' db next m rs rr W Reg Words)as[packet[step[Run[Jobs Cost]]]].
     eexists;exists(d+step),(v+step);split;[eapply RAMPortTrace.link;[exact Path|apply RadixBackendWire.physical,Run]|split].
     * left;exists ws;split;[exact Text|split;[exact W|rewrite Good;unfold events;exists lib,m,rs,rr,ids,bank,a,m',rs',rr',ids',db,next,packet;repeat first[assumption|split];reflexivity]].
     * assert(N:length bs=Serial.bits(S b)q)by(rewrite <-Text;apply length_uniform,W).
       pose proof(@RadixCompactRate.fields b q)as Scale;fold w in Scale;rewrite <-N in Scale;fold q w in Cost,Storage.
       unfold budget;eapply add_cost;[exact Log|exact Depth|exact Work|exact(@charges q w _ step _ _ Scale Storage Cost)].
   + exists g,d,v;split;[exact Path|split;[left;exists ws;split;[exact Text|split;[exact W|now rewrite Good]]|apply extend_cost;assumption]].
 - exists g,d,v;split;[exact Path|split;[right;auto|apply extend_cost;assumption]]. Qed.
End Events.
Print Assumptions serial.
