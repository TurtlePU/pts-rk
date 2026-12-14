From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetBitVerdict NetAdd NetFrontRates PRAMPortData RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion
 RAMPortInjection RAMPortGraft PRAMPortSignature NetNativeRules NetPortNative NetFrontPorts.
From PTSrk.ExplicitPTS.research Require Import RadixRAMTreeWidth RadixRAMTreeSerial.
From PTSrk.ExplicitPTS.research Require RadixReaderWire RadixOrdinaryLift.
From PTSrk.ExplicitPTS.research Require RadixPoolSerial RadixRAMTreeNames RadixPoolRaw RadixOperandWidth RadixFront RadixBackendRecord RadixBackendRows RadixBackendScope RadixBackendFrame RadixBackendStream.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Local Arguments RadixPoolMerge.L {_ _} _.
Local Arguments RadixPoolMerge.R {_ _} _.
Lemma lift_run c g h d v:RadixBackendWire.path pos table g d v h->RadixBackendWire.path positive(rules c)(@place _ _ Core unit g)d v(place Core h).
Proof. intro Run;pose proof(@RadixBackendWire.transferred _ _ _ _ Core var pos positive table(rules c)(fun _=>eq_refl)(fun _ _=>eq_refl) _ _ _ _ Run)as H;unfold graft in H;rewrite !graph_id in H;exact H. Qed.
Lemma prefix c d p q: NetBits.run c d p q->RadixBackendWire.path positive(rules c)(RadixFront.state dat Word Reader(Core value)Failure Start p)d d(RadixFront.state dat Word Reader(Core value)Failure Start q).
Proof. apply(@RadixReaderWire.prefix host dat Word Reader(Core value)Failure positive(rules c)c (fun _=>eq_refl)(fun _=>eq_refl)(fun _=>eq_refl)(fun _ _=>eq_refl)(fun _ _=>eq_refl)). Qed.
Theorem serial c ws:0<c->Forall(fun x:list bool=>length x=NetBits.width c(length ws))ws->
 exists g d,RadixBackendWire.path positive(rules c)(input c(concat ws))d d g /\outcome(NetBits.width c(length ws))ws g /\
 d<=(16*2200+4000*c)*(length(concat ws)+1).
Proof.
 intros C0 Width;destruct(serial_bit_bank c ws C0 Width)as[r[t[Front[Rg[E Bnd]]]]].
 set(q:=length ws)in *;set(w:=NetBits.width c q)in *;assert(Q:q<2^w).
 { pose proof(ex_bound q)as[_ U];unfold w,NetBits.width;assert(exponent q<=c*exponent q)by nia.
   eapply Nat.lt_le_trans;[|apply Nat.pow_le_mono_r;[lia|eassumption]];lia. }
 destruct(@RadixRAMTreeNames.prepared w ws t Q Width Rg E)as[g[d[Run[Out Charge]]]];fold q in Charge.
 assert(Good:Forall RadixBackendRecord.legal_leaf(NetWords.words t)).
 { rewrite E;apply Forall_app;split;[apply Forall_map,Forall_forall;intros y _;right;eauto|apply Forall_forall;intros y H;apply repeat_spec in H;now left]. }
 assert(Launch:RadixBackendWire.path positive(rules c)(RadixFront.state dat Word Reader(Core value)Failure Start(Pack(Answer t)))1 1(place Core(RadixRAMTreeNames.raw true t))).
 { rewrite installed;apply RadixBackendWire.one,RadixBackendWire.firing;unfold RadixFront.state,RadixFront.entry;cbn [bit_frame word_frame body map List.app place rename].
   rewrite rename_lit by(eapply RadixBackendRecord.no_wires;eassumption);reflexivity. }
 exists(place Core g),(r+(1+d));split.
 - eapply RadixBackendWire.link;[|eapply RadixBackendWire.link;[exact Launch|apply lift_run,Run]].
   apply prefix,Front.
 - split;[exists t,g;auto|].
   pose proof(length_uniform _ ws Width)as Len;fold q w in Len.
   assert(Wpos:0<w)by(unfold w,NetBits.width;pose proof(exponent_pos q);nia).
   set(n:=length(concat ws))in *;assert(D0:d<=2200*(q+1)*(w+6))by exact Charge.
   destruct q as[|q0]eqn:N.
   + assert(H0:w=c)by(unfold w,NetBits.width,exponent;change(c*1=c);lia).
     change(n=0*w)in Len. rewrite Nat.mul_0_l in Len. clear -D0 Len Bnd H0;rewrite Len in Bnd|-*;rewrite H0 in D0;cbn [Nat.add]in D0;rewrite ?Nat.mul_1_r in Bnd|-*;nia.
   + assert(SQ:S q0<=n)by nia;assert(SW:w<=n)by nia;clear -D0 Len Bnd SQ SW;nia.
Qed.
Theorem impossible_length c bs:0<c->(forall q,length bs<>Serial.bits c q)->exists d,
 RadixBackendWire.path positive(rules c)(input c bs)d d(RadixFront.result dat []) /\
 RadixFront.observe project(RadixFront.result dat [])=Some [] /\d<=(31+4*c)*(length bs+2).
Proof. intros C Bad;destruct(serial_bit_reject c bs C Bad)as[r[Run Bnd]];exists(r+1);split;[eapply RadixBackendWire.link;[apply prefix,Run|apply RadixBackendWire.one,RadixBackendWire.firing;reflexivity]|split;[reflexivity|nia]]. Qed.
Theorem raw c bs : 0<c -> exists g d,
 RadixBackendWire.path positive(rules c)(input c bs)d d g /\
 ((exists ws,concat ws=bs /\ Forall(fun x:list bool=>length x=NetBits.width c(length ws))ws /\ outcome(NetBits.width c(length ws))ws g) \/
  ((forall q,length bs<>Serial.bits c q) /\ g=RadixFront.result dat [])) /\
 d<=(16*2200+4000*c)*(length bs+2).
Proof.
 intro C0;destruct(bracket c(length bs)C0)as[q[L U]].
 destruct(Nat.eq_dec(length bs)(Serial.bits c q))as[E|N].
 - set(ws:=chunks q(NetBits.width c q)bs).
   destruct(@chunk_spec q(NetBits.width c q)bs E)as[Back[Count Width]];fold ws in Back,Count,Width.
   assert(F:Forall(fun x:list bool=>length x=NetBits.width c(length ws))ws)by now rewrite Count.
   destruct(@serial c ws C0 F)as[g[d[P[O B]]]];rewrite Back in P,B;exists g,d;split;[exact P|split;[left;eauto|nia]].
 - assert(No:forall j,length bs<>Serial.bits c j).
   { intro j;destruct(Nat.le_gt_cases j q);[pose proof(NetBitVerdict.monotone_bits c j q H)|pose proof(NetBitVerdict.monotone_bits c(S q)j H)];lia. }
   destruct(@impossible_length c bs C0 No)as[d[P[_ B]]];exists(RadixFront.result dat []),d;split;[exact P|split;[right;auto|nia]].
Qed.
Print Assumptions raw.
Print Assumptions serial.
Print Assumptions impossible_length.

