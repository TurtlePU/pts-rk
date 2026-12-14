From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetBits CompactScope RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection Serial.
From PTSrk.ExplicitPTS.research Require RadixCompactChecked RadixCompactVerdict RadixCompactRate.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Section Serial.
Variable b:nat.
Local Abbreviation T:=(RadixCompactMachine.label b).
Local Abbreviation back:=(@RadixCompactMachine.back b).
Local Abbreviation pos:=(@RadixCompactMachine.pos b).
Local Abbreviation tab:=(@RadixCompactMachine.table b).
Definition entry:=@RadixCompactEvents.input b.
Definition flag:=@RadixCompactChecked.flag b.
Lemma early:@RadixCompactEvents.rejected b=flag false. Proof. reflexivity. Qed.
Lemma prior d v first middle last n t:d<=first*n->v<=first*n*t->
 d<=(first+middle+last)*n /\v<=(first+middle+last)*n*t.
Proof. intros D V;rewrite !Nat.mul_add_distr_r;lia. Qed.
(** Every stage runs on the same initial stream. In particular neither an
    acceptance test nor a preconstructed list of jobs is given to the net. *)
Theorem raw:2<=S b->exists C,forall bs,exists d v,
 RAMPortTrace.path pos tab(entry bs)d v(flag(RadixSerial.decide false(S b)bs)) /\
 d<=C*(length bs+2) /\ v<=C*(length bs+2)*Nat.log2_up(length bs+2).
Proof. intro Margin;destruct(@RadixCompactVerdict.run b T back pos tab(fun _=>eq_refl)(@RadixCompactMachine.back_hit b)(@RadixCompactMachine.native_table b))as[K Finish].
 exists(RadixCompactEvents.budget b+RadixCompactChecked.rate b+K);intro bs;
 destruct(@RadixCompactEvents.serial b bs)as[g[d[v[Path[Decision[D V]]]]]].
 assert(Log:1<=Nat.log2_up(length bs+2))by(change(Nat.log2_up 2<=Nat.log2_up(length bs+2));apply Nat.log2_up_le_mono;lia).
 destruct Decision as[[ws[Text[Width Kind]]]|[Bad G]].
 - destruct(RadixBackendScope.accepted false ws)eqn:Good.
   + assert(SerialN:Serial.bits(S b)(length ws)=length bs)by(rewrite <-Text;symmetry;apply length_uniform,Width).
     destruct(@RadixCompactChecked.file_ok b ws g (length bs) (f_equal (@length bool)(eq_sym Text))Width Good Kind)
      as(lib&m&rs&rr&ids&bank&reqs&out&u&Parse&Scope&Reg&Words&Val&Roots&Positions&Mass&Dirs&Order&Issued&Run&Cost).
     assert(Limit:size(RadixMasterSocket.launch b (length ws)lib m rs rr bank)<=RadixMasterSpace.raw_cap b(Serial.bits(S b)(length ws)))by(now rewrite SerialN).
     destruct(Finish ws lib m rs rr ids bank reqs out Width Good Reg Words Parse Scope Val Roots Positions Limit Dirs Order Issued)as[r[z[Done[R Z]]]];
     rewrite SerialN in R,Z;exists(d+(u+r)),(v+(u+z));split.
     * replace(RadixSerial.decide false(S b)bs)with(CompactScope.check lib)by(rewrite <-Text;symmetry;apply RadixCompactRaw.file_answer;try assumption;lia).
       eapply RAMPortTrace.link;[exact Path|eapply RAMPortTrace.link;[apply RadixBackendWire.physical,Run|exact Done]].
     * eapply RadixCompactRate.prefix_suffix;[exact Log|exact D|exact V|exact Cost|apply Nat.le_refl|exact R|exact Z].
   + assert(No:RadixSerial.decide false(S b)bs=false)by(rewrite <-Text;apply RadixCompactRaw.scope_reject;try assumption;lia).
     rewrite No;exists d,v;split;[now rewrite <-early,<-Kind|apply prior;assumption].
 - rewrite(@RadixCompactRaw.length_reject false(S b)bs Margin Bad);exists d,v;split;[now rewrite <-early,<-G|apply prior;assumption]. Qed.
End Serial.
Print Assumptions raw.
