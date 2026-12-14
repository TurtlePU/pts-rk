From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetBitVerdict NetAdd NetFrontRates PRAMPortData RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection RAMPortGraft PRAMPortSignature NetNativeRules NetPortNative NetFrontPorts.
From PTSrk.ExplicitPTS.research Require Import RadixSerialCatalogPorts.
From PTSrk.ExplicitPTS.research Require RadixSerialCatalogBank RadixPoolSerial RadixFront RadixReaderWire.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Definition dat h:=Front(RadixPoolSerial.dat h).
Definition word s:=Front(RadixPoolSerial.Word s).
Definition bit s:=Front(RadixPoolSerial.Reader s).
Definition ready:=Front(RadixPoolSerial.Core RadixPoolSerial.value).
Definition fail:=Front RadixPoolSerial.Failure.
Definition start:=Front RadixPoolSerial.Start.
Definition input c bs:=RadixFront.input dat word bit ready fail start c bs.
Definition project x:=match x with Front y=>RadixPoolSerial.project y|_=>None end.
Lemma datum_map {A:Set}(f:nat->term RadixPoolSerial.host A)t:rename Front(datum RadixPoolSerial.dat f t)=datum dat(fun k=>rename Front(f k))t.
Proof. induction t;cbn[datum rename map];rewrite ?IHt,?IHt1,?IHt2,?IHt3;reflexivity. Qed.
Definition lifted_frame (f:@NetFrontPorts.frame RadixPoolSerial.host):@NetFrontPorts.frame label:=match f with wait s x xs=>wait(Front s)x xs|send s xs=>send(Front s)xs end.
Lemma frame_map {A:Set} f (q:@NetFrontPorts.frame RadixPoolSerial.host)(o:term RadixPoolSerial.host A):place Front(body RadixPoolSerial.dat f q o)=body dat(fun k=>rename Front(f k))(lifted_frame q)(rename Front o).
Proof. assert(M:forall xs,map(rename Front)(map(datum RadixPoolSerial.dat f)xs)=map(datum dat(fun k=>rename Front(f k)))xs).
 { intro xs;rewrite map_map;apply map_ext;intro z;apply datum_map. }
 destruct q;cbn[body lifted_frame place rename];rewrite ?map_app,?M,?datum_map;reflexivity. Qed.
Lemma word_rule c h k:table c(dat h)(word k)=wrow dat word ready h k.
Proof. assert(R:RadixPoolSerial.rules c(RadixPoolSerial.dat h)(RadixPoolSerial.Word k)=wrow RadixPoolSerial.dat RadixPoolSerial.Word(RadixPoolSerial.Core RadixPoolSerial.value)h k)by reflexivity.
 unfold table,dat at 1,word at 1;rewrite R;unfold wrow;destruct(NetWords.rule k h)as[q|];[cbn[option_map];rewrite frame_map;destruct q;reflexivity|reflexivity]. Qed.
Lemma bit_rule c h k:table c(dat h)(bit k)=brow dat word bit ready fail c h k.
Proof. assert(R:RadixPoolSerial.rules c(RadixPoolSerial.dat h)(RadixPoolSerial.Reader k)=brow RadixPoolSerial.dat RadixPoolSerial.Word RadixPoolSerial.Reader(RadixPoolSerial.Core RadixPoolSerial.value)RadixPoolSerial.Failure c h k)by reflexivity.
 unfold table,dat at 1,bit at 1;rewrite R;unfold brow;destruct(NetBits.rule c k h)as[q|];[cbn[option_map];rewrite frame_map;destruct q as[s t ts | |bank];try destruct bank;reflexivity|reflexivity]. Qed.
Definition state (c:nat) cf:=RadixFront.state dat word bit ready fail start cf.
Lemma prefix_wire c d p q:NetBits.run c d p q->RadixBackendWire.path pos(table c)(state c p)d d(state c q).
Proof. apply(@RadixReaderWire.prefix label dat word bit ready fail pos(table c)c (fun _=>eq_refl)(fun _=>eq_refl)(fun _=>eq_refl)(word_rule c)(bit_rule c)). Qed.
Lemma prefix c d p q:NetBits.run c d p q->RAMPortTrace.path pos(table c)(state c p)d d(state c q).
Proof. intro P;apply RadixBackendWire.physical,prefix_wire,P. Qed.
Lemma launch_wire c t:NetWords.wires t=[]->RadixBackendWire.path pos(table c)(state c(Pack(Answer t)))1 1(RadixSerialCatalogBank.input t).
Proof. intro No;unfold RadixSerialCatalogBank.input,RadixSerialCatalogBank.raw;rewrite RadixPoolSerial.installed;
 apply RadixBackendWire.one,RadixBackendWire.firing;unfold state,RadixFront.state,RadixFront.entry;cbn[bit_frame word_frame body map List.app place rename].
 assert(E:rename(fun x=>Front(RadixPoolSerial.Core x))(@RadixPoolSerial.lit unit t)=RadixFront.literal dat t).
 { rewrite <-rename_twice,RadixPoolSerial.rename_lit by exact No;unfold RadixFront.literal;rewrite datum_map;reflexivity. }
 rewrite E;reflexivity. Qed.
Lemma launch c t:NetWords.wires t=[]->RAMPortTrace.path pos(table c)(state c(Pack(Answer t)))1 1(RadixSerialCatalogBank.input t).
Proof. intro N;apply RadixBackendWire.physical,launch_wire,N. Qed.
Definition classified w ws g:=exists bank,RadixSerialCatalogBank.result w ws bank g /\
 NetWords.regular(Nat.log2_up(length ws))bank /\NetWords.words bank=map stream ws++repeat Blank(2^Nat.log2_up(length ws)-length ws).
Theorem serial_wire c ws:0<c->Forall(fun x:list bool=>length x=NetBits.width c(length ws))ws->
 exists g d,RadixBackendWire.path pos(table c)(input c(concat ws))d d g /\classified(NetBits.width c(length ws))ws g /\
 d<=(13*2800+4000*c)*(length(concat ws)+1).
Proof.
 intros C0 Width;destruct(serial_bit_bank c ws C0 Width)as[r[t[FrontRun[Rg[E Bnd]]]]].
 set(q:=length ws)in *;set(w:=NetBits.width c q)in *;assert(Q:q<2^w).
 { pose proof(ex_bound q)as[_ U];unfold w,NetBits.width;assert(exponent q<=c*exponent q)by nia;
   eapply Nat.lt_le_trans;[|apply Nat.pow_le_mono_r;[lia|eassumption]];lia. }
 destruct(@RadixSerialCatalogBank.compact c w ws t Q Width Rg E)as[g[d[Run[Out Charge]]]];fold q in Charge.
 assert(Good:Forall RadixBackendRecord.legal_leaf(NetWords.words t)).
 { rewrite E;apply Forall_app;split;[apply Forall_map,Forall_forall;intros y _;right;eauto|apply Forall_forall;intros y H;apply repeat_spec in H;now left]. }
 exists g,(r+(1+d));split.
 - eapply RadixBackendWire.link;[apply prefix_wire,FrontRun|eapply RadixBackendWire.link;[apply launch_wire;eapply RadixBackendRecord.no_wires;eassumption|exact Run]].
 - split;[exists t;auto|].
   pose proof(length_uniform _ ws Width)as Len;fold q w in Len;assert(Wpos:0<w)by(unfold w,NetBits.width;pose proof(exponent_pos q);nia).
   set(n:=length(concat ws))in *;destruct q as[|q0]eqn:N.
   + assert(H0:w=c)by(unfold w,NetBits.width,exponent;change(c*1=c);lia).
     change(n=0*w)in Len;rewrite Nat.mul_0_l in Len;clear -Charge Len Bnd H0;rewrite Len in Bnd|-*;rewrite H0 in Charge;cbn[Nat.add]in Charge;rewrite ?Nat.mul_1_r in Bnd|-*;nia.
   + assert(SQ:S q0<=n)by nia;assert(SW:w<=n)by nia;clear -Charge Len Bnd SQ SW;nia. Qed.
Theorem serial c ws:0<c->Forall(fun x:list bool=>length x=NetBits.width c(length ws))ws->
 exists g d,RAMPortTrace.path pos(table c)(input c(concat ws))d d g /\classified(NetBits.width c(length ws))ws g /\
 d<=(13*2800+4000*c)*(length(concat ws)+1).
Proof. intros H W;destruct(@serial_wire c ws H W)as[g[d[P E]]];exists g,d;split;[apply RadixBackendWire.physical,P|exact E]. Qed.
Theorem impossible_length_wire c bs:0<c->(forall q,length bs<>Serial.bits c q)->exists d,
 RadixBackendWire.path pos(table c)(input c bs)d d(RadixFront.result dat []) /\
 RadixFront.observe project(RadixFront.result dat [])=Some [] /\d<=(31+4*c)*(length bs+2).
Proof. intros C Bad;destruct(serial_bit_reject c bs C Bad)as[r[Run Bnd]];exists(r+1);split.
 - eapply RadixBackendWire.link;[apply prefix_wire,Run|apply RadixBackendWire.one,RadixBackendWire.firing;reflexivity].
 - split;[reflexivity|nia]. Qed.
Theorem impossible_length c bs:0<c->(forall q,length bs<>Serial.bits c q)->exists d,
 RAMPortTrace.path pos(table c)(input c bs)d d(RadixFront.result dat []) /\
 RadixFront.observe project(RadixFront.result dat [])=Some [] /\d<=(31+4*c)*(length bs+2).
Proof. intros H N;destruct(@impossible_length_wire c bs H N)as[d[P E]];exists d;split;[apply RadixBackendWire.physical,P|exact E]. Qed.
Theorem raw_wire c bs : 0<c -> exists g d,
 RadixBackendWire.path pos(table c)(input c bs)d d g /\
 ((exists ws,concat ws=bs /\ Forall(fun x:list bool=>length x=NetBits.width c(length ws))ws /\classified(NetBits.width c(length ws))ws g) \/
 ((forall q,length bs<>Serial.bits c q) /\g=RadixFront.result dat [])) /\ d<=(13*2800+4000*c)*(length bs+2).
Proof. intro C0;destruct(bracket c(length bs)C0)as[q[L U]];destruct(Nat.eq_dec(length bs)(Serial.bits c q))as[E|N].
 - set(ws:=chunks q(NetBits.width c q)bs);destruct(@chunk_spec q(NetBits.width c q)bs E)as[Back0[Count Width]];fold ws in Back0,Count,Width.
   assert(F:Forall(fun x:list bool=>length x=NetBits.width c(length ws))ws)by now rewrite Count.
   destruct(@serial_wire c ws C0 F)as[g[d[P[O B]]]];rewrite Back0 in P,B;exists g,d;split;[exact P|split;[left;eauto|nia]].
 - assert(No:forall j,length bs<>Serial.bits c j).
   { intro j;destruct(Nat.le_gt_cases j q);[pose proof(NetBitVerdict.monotone_bits c j q H)|pose proof(NetBitVerdict.monotone_bits c(S q)j H)];lia. }
   destruct(@impossible_length_wire c bs C0 No)as[d[P[_ B]]];exists(RadixFront.result dat []),d;split;[exact P|split;[right;auto|nia]]. Qed.
Theorem raw c bs : 0<c -> exists g d,
 RAMPortTrace.path pos(table c)(input c bs)d d g /\
 ((exists ws,concat ws=bs /\ Forall(fun x:list bool=>length x=NetBits.width c(length ws))ws /\classified(NetBits.width c(length ws))ws g) \/
 ((forall q,length bs<>Serial.bits c q) /\g=RadixFront.result dat [])) /\ d<=(13*2800+4000*c)*(length bs+2).
Proof. intro H;destruct(@raw_wire c bs H)as[g[d[P E]]];exists g,d;split;[apply RadixBackendWire.physical,P|exact E]. Qed.
Print Assumptions raw_wire.
Print Assumptions raw.
