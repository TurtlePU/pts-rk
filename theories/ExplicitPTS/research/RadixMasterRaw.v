From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetAdd NetVector NetFrontRates PRAMNames Intervals CompactScope CompactRecords RecordCodec RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection RAMPortGraft.
From PTSrk.ExplicitPTS.research Require Import RadixMasterFeed.
From PTSrk.ExplicitPTS.research Require RadixMasterSocket RadixMasterHeader RadixSerialCatalog RadixSerialCatalogBank RadixAtlasFields.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Section Serial.
Variable b:nat.
Local Abbreviation lab:=(label b).
Definition input bs:=place (@Front b)(RadixSerialCatalog.input(S b)bs).
Definition reject:=place (@Front b)(RadixFront.result RadixSerialCatalog.dat []).
Definition classified ws(g:graph lab unit):=
 let q:=length ws in let w:=NetBits.width(S b)q in let f:=S(S(S(S(S w)))) in
 if RadixBackendScope.accepted false ws then exists lib m rs rr ids t,
 CompactRecords.parse(records(map number ws))=Some lib /\scoped_file lib=true /\
 NetWords.regular(Nat.log2_up q)t /\NetWords.words t=map NetBits.stream ws++repeat NetWords.Blank(2^Nat.log2_up q-q) /\
 let ts:=RadixJointBounds.forest lib in RadixInternKeys.valid f m rs /\
 Forall2(RadixInternKeys.has rs)(map(RadixInternKeys.encode f)ts)rr /\
 Forall2(RadixInternKeys.has rs)(map(fun z=>RadixInternKeys.encode f(fst z))(RadixSpanBank.sites 0 ts))ids /\g=RadixMasterSocket.launch b q lib m rs rr t
 else g=reject.
Lemma width_fits q:q<2^NetBits.width(S b)q.
Proof. pose proof(NetBits.ex_bound q)as[_ U];unfold NetBits.width;eapply Nat.lt_le_trans;[|apply Nat.pow_le_mono_r with(b:=NetBits.exponent q);lia];lia. Qed.
Lemma cost q w n e d:w=NetBits.width(S b)q->n=q*w->
 d<=(13*2800+4000*S b)*(n+2)->e<=500*(q+1)*(w+5)->d+e<=(13*2800+5000*(S b)+4000)*(n+2).
Proof. intros Width Len D E;assert(W:0<w)by(rewrite Width;unfold NetBits.width;pose proof(NetBits.exponent_pos q);nia);
 destruct q as[|q];[rewrite Width in E;change(NetBits.width(S b)0)with(S b*1)in E;cbn[Nat.add Nat.mul]in Len;nia|].
 assert(S q<=n)by nia;assert(w<=n)by nia;nia. Qed.
Theorem raw bs:exists g d,RadixBackendWire.path (@pos b)(@table b)(input bs)d d g /\
 ((exists ws,concat ws=bs /\Forall(fun x:list bool=>length x=NetBits.width(S b)(length ws))ws /\classified ws g) \/
 ((forall q,length bs<>Serial.bits(S b)q) /\g=reject)) /\ d<=(13*2800+5000*(S b)+4000)*(length bs+2).
Proof.
 destruct(@RadixSerialCatalog.raw_wire(S b)bs ltac:(lia))as[g[d[P[O D]]]].
 pose proof(@RadixMasterHeader.transfer b _ unit unit (@Front b)(@var lab unit)RadixSerialCatalogPorts.pos(RadixSerialCatalogPorts.table(S b))
 (fun _=>eq_refl)(@fhit b)_ _ _ _ P)as Run;unfold graft in Run;rewrite !graph_id in Run.
 destruct O as[[ws[C[Wd[t[Out[Rg Eq]]]]]]|[Bad ->]].
 - unfold RadixSerialCatalogBank.result in Out;set(q:=length ws)in *;set(w:=NetBits.width(S b)q)in *;destruct(RadixBackendScope.accepted false ws)eqn:OK.
   + destruct Out as[lib[m[rs[rr[ids[Parse[Sc[Good[Roots[Names ->]]]]]]]]]].
     assert(Fit:RadixCatalog.operands_size(RadixOperands.file_operands lib)<=q)by(pose proof(RadixAtlasFields.pin_bound _ Parse)as B;now rewrite length_map in B).
     destruct(@RadixMasterSocket.connect b q lib m rs rr t Fit(width_fits q))as[e[Go Charge]].
     exists(RadixMasterSocket.launch b q lib m rs rr t),(d+e);split;[eapply RadixBackendWire.link;[exact Run|exact Go]|split].
     * left;exists ws;split;[exact C|split;[exact Wd|unfold classified;fold q w;rewrite OK;exists lib,m,rs,rr,ids,t;repeat first[assumption|split];reflexivity]].
     * eapply cost;[reflexivity|rewrite <-C;apply(length_uniform _ _ Wd)|exact D|exact Charge].
   + subst g;exists reject,d;split;[exact Run|split;[left;exists ws;split;[exact C|split;[exact Wd|unfold classified;now rewrite OK]]|nia]].
 - exists reject,d;split;[exact Run|split;[right;auto|nia]]. Qed.
End Serial.
Print Assumptions raw.
