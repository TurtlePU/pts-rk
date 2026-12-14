From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetAdd NetVector PRAMPortData CompactRecords CompactScope RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection RAMPortGraft RecordCodec Serial.
From PTSrk.ExplicitPTS.research Require RadixCompactBanks RadixMapped.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Lemma placed_graft {L U T A B:Set}(j:U->T)(i:L->U)(f:A->term U B)(g:graph L A):
 place j(graft i f g)=graft(fun s=>j(i s))(fun a=>rename j(f a))g.
Proof. unfold graft;now rewrite plugging,place_twice. Qed.

(** The parallel serial reader runs in the final rule table. Only its closed
    sequential continuation is transported by preservation of active pairs. *)
Section Installed.
Context {T:Set}(b:nat)(j:RadixCompactWidthHost.label b->T)(p:T->bool)
 (rules:T->T->option(graph@{Set Set Set Set} T nat)).
Hypotheses(pol:forall x,p(j x)=RadixCompactWidthHost.pos x)
 (active:forall x y g,RadixCompactWidthHost.table x y=Some g->rules(j x)(j y)=Some(place j g)).
Local Abbreviation source:=(fun x=>j(@RadixCompactWidthHost.base b x)).
Local Abbreviation master:=(fun x=>source(@RadixParkHost.old b(@RadixFinalPorts.master b x))).
Hypothesis exact_master:forall x y,rules(master x)(master y)=option_map(place master)(RadixScatterNextMaster.table x y).
Lemma park_hit x y g:RadixParkRestart.table x y=Some g->rules(source x)(source y)=Some(place source g).
Proof. intro H;pose proof(@active _ _ _ (@RadixCompactWidthHost.base_hit b x y g H))as K;now rewrite place_twice in K. Qed.
Lemma output:rename j(@RadixCompactRaw.out _ b(@RadixCompactWidthHost.base b))=@RadixCompactRaw.out T b source.
Proof. unfold RadixCompactRaw.out;now rewrite rename_twice. Qed.
Lemma mounted(g:graph (RadixParkHost.label b) unit):
 place j(graft (@RadixCompactWidthHost.base b)(fun _:unit=>@RadixCompactRaw.out _ b(@RadixCompactWidthHost.base b))g)=graft source(fun _:unit=>@RadixCompactRaw.out T b source)g.
Proof. rewrite placed_graft;apply graph_ext;intro;apply output. Qed.
Definition prepared_data n ws(g:graph T unit):=exists z,@RadixCompactBanks.accepted b n ws z /\ g=place j z.
Definition input:=@RadixCompactRaw.input T b source.
Definition rejected:=@RadixCompactRaw.false_ T b source.
Theorem serial bs:exists g d v,RAMPortTrace.path p rules(input bs)d v g /\
 ((exists ws,concat ws=bs /\Forall(fun x:list bool=>length x=NetBits.width(S b)(length ws))ws /\
  if RadixBackendScope.accepted false ws then prepared_data(length bs)ws g else g=rejected)
 \/((forall q,length bs<>Serial.bits(S b)q)/\g=rejected)) /\
 d<=RadixCompactBanks.budget b*(length bs+2) /\v<=RadixCompactBanks.budget b*(length bs+2)*Nat.log2_up(length bs+2).
Proof.
 destruct(@RadixCompactRaw.raw T b source p rules(fun s=>pol(@RadixCompactWidthHost.base b s))park_hit exact_master bs)as(g&d&v&Path&Outcome&Depth&Work).
 assert(Log:1<=Nat.log2_up(length bs+2))by(change(Nat.log2_up 2<=Nat.log2_up(length bs+2));apply Nat.log2_up_le_mono;lia).
 destruct Outcome as[[ws[Text[Width OK]]]|[Bad G]].
 - unfold RadixCompactRaw.outcome in OK;set(q:=length ws)in *;set(w:=NetBits.width(S b)q)in *;destruct(RadixBackendScope.accepted false ws)eqn:Good.
   + destruct OK as(lib&m&rs&rr&ids&bank&pt&Parse&Scope&Reg&Words&Val&Roots&Positions&Mass&Db&Rep&Fit&->).
     destruct(RadixOperandForest.complete Rep)as[a[-> Eq]];symmetry in Eq.
     destruct(@RadixCompactWidth.prepared b unit w ws lib a bank(RadixCompactBanks.socket b q lib m rs rr bank)(@RadixMasterRaw.width_fits b q)Parse Scope Eq Fit)
      as(m'&rs'&rr'&ids'&raw&next&z&V'&R'&F'&N'&S'&L'&B'&Last&Cost&Storage).
     specialize(Storage Width Reg Words).
     pose proof(@RadixBackendWire.link _ _ _ _ _ _ _ _ (@RadixCompactBanks.opened b q lib a m rs rr bank) _ _ _ Last)as Tail.
     pose proof(@RadixMapped.mapped _ _ unit j _ p _ rules pol active _ _ _ _ Tail)as Transport.
     eexists;exists(d+(1+z)),(v+(1+z));split.
     * eapply RAMPortTrace.link;[exact Path|apply RadixBackendWire.physical;rewrite <-mounted;exact Transport].
     * split;[left;exists ws;split;[exact Text|split;[exact Width|rewrite Good;eexists;split;[unfold RadixCompactBanks.accepted;fold q w;exists lib,m,rs,rr,ids,bank,a,m',rs',rr',ids',raw,next;repeat first[assumption|split]|];reflexivity]]|].
       assert(N:length bs=Serial.bits(S b)q)by(rewrite <-Text;apply length_uniform,Width).
       pose proof(@RadixVerdictFeed.work_per_stream b q)as Max;rewrite <-N in Max;fold q w in Max,Cost;unfold RadixCompactBanks.budget;nia.
   + exists g,d,v;split;[exact Path|split;[left;exists ws;split;[exact Text|split;[exact Width|now rewrite Good]]|unfold RadixCompactBanks.budget;nia]].
 - exists g,d,v;split;[exact Path|split;[right;auto|unfold RadixCompactBanks.budget;nia]]. Qed.
End Installed.
Print Assumptions serial.
