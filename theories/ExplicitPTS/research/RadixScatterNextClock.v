From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia Arith.Arith Ring.
From PTSrk.ExplicitPTS Require Import NetBits Serial RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortInjection NetNativeRules NetPortNative.
From PTSrk.ExplicitPTS.research Require Import RadixPorts.
From PTSrk.ExplicitPTS.research Require RadixScatterNextLinearTrace RadixScatterNextTemplates RadixScatterNextInputs RadixPaddedGather RadixWork RadixScatterNextRawInstruction.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Module T:=RadixScatterNextTemplates.
Inductive cmd:Set:=Floor(s:T.skip)(odd:bool)|Sized|Tick|Walk|Pop(b:bool)|Cloned|AtLeaf|Left|Right|Done.
Inductive symbol:Set:=Sort(s:RadixPorts.symbol)|Ctl(c:cmd).
Definition positive s:=match s with Sort a=>RadixPorts.positive a|Ctl Sized|Ctl Cloned|Ctl Done=>true|_=>false end.
Definition arity s:=match s with Sort a=>RadixPorts.aux a|Ctl(Floor _ _)|Ctl Tick|Ctl Done=>2|_=>1 end.
Definition c {A:Set}s(ws:list(term symbol A)):=node(Ctl s)ws.
Definition z {A:Set}:term symbol A:=node(Sort RadixPorts.EndKey)[].
Definition bit {A:Set} b(t:term symbol A):=node(Sort(RadixPorts.Digit b))[t].
Definition v:=@var symbol nat.
Definition table p n:option(graph symbol nat):=match p,n with
 |Sort(RadixPorts.Digit _),Ctl(Floor s odd)=>let g:=match s with T.Zero=>if odd then bit true(v 1)else v 1|_=>v 1 end in
  Some(equation(v 0)(c(Floor(T.down s)(match s with T.Zero=>negb odd|_=>odd end))[g;v 2]))
 |Sort RadixPorts.EndKey,Ctl(Floor _ _)=>Some(equation(c Sized[v 0])(v 1))
 |Sort RadixPorts.EndKey,Ctl Tick=>Some(equation(v 0)(c Walk[c AtLeaf[v 1]]))
 |Sort(RadixPorts.Digit true),Ctl Tick=>Some(equation(v 0)(c Tick[v 1;c Left[v 2]]))
 |Sort RadixPorts.EndKey,Ctl Walk=>Some(equation(c Cloned[z])(v 0))
 |Sort(RadixPorts.Digit b),Ctl Walk=>Some(equation(v 0)(c Walk[c(Pop b)[v 1]]))
 |Ctl Cloned,Ctl(Pop b)=>Some(equation(c Cloned[bit b(v 0)])(v 1))
 |Ctl Cloned,Ctl AtLeaf=>Some(equation(c Done[z;v 0])(v 1))
 |Ctl Done,Ctl Left=>Some(equation(v 0)(c Tick[v 1;c Right[v 2]]))
 |Ctl Done,Ctl Right=>Some(equation(c Done[bit true(v 0);v 1])(v 2))|_,_=>None end.
Definition checked p n:=match table p n with None=>true|Some g=>positive p && negb(positive n) && conserved(free_names g)(seq 0(arity p+arity n)) && bound_ok g && graph_arity arity g && (size g<=?5)end.
Lemma all_rows p n:checked p n=true.
Proof. destruct p as[s|p],n as[t|n];try destruct s;try destruct t;try destruct p;try destruct n;repeat match goal with b:bool|-_=>destruct b|s:T.skip|-_=>destruct s end;reflexivity. Qed.
Theorem signature:rules_well_formed positive arity table 5.
Proof. intros p n rhs E;pose proof(all_rows p n)as H;unfold checked in H;rewrite E,!andb_true_iff,negb_true_iff,Nat.leb_le in H;destruct H as[[[[[P N] F] B] A] Size];repeat split;auto using conservation,internal_ok. Qed.
Definition word {X:Set} bs:=rename Sort(@RadixPorts.bits X bs).
Definition gauge {X:Set} n:term symbol X:=word(repeat true n).
Local Abbreviation run:=(RadixScatterNextLinearTrace.line positive table).
Lemma halving {X:Set} n:forall bs k(o:term symbol X),length bs=2*n->
 run(equation(word bs)(c(Floor T.Zero false)[gauge k;o]))(S(length bs))(equation(c Sized[gauge(k+n)])o).
Proof. induction n;intros[|b[|b' bs]] k o B;cbn [length]in B|-*;try lia.
 - rewrite Nat.add_0_r;apply RadixScatterNextLinearTrace.once;reflexivity.
 - replace(k+S n)with(S k+n)by lia;eapply RadixScatterNextLinearTrace.fire with(g:=equation(word(b'::bs))(c(Floor T.Zero true)[gauge k;o]));[destruct b;reflexivity|].
   eapply RadixScatterNextLinearTrace.fire with(g:=equation(word bs)(c(Floor T.Zero false)[gauge(S k);o]));[destruct b';reflexivity|];apply IHn;lia. Qed.
Lemma gauge_size {X:Set} bs e(o:term symbol X):length bs=6+2*e->
 run(equation(word bs)(c(Floor T.Six false)[gauge 15;o]))(S(length bs))(equation(c Sized[gauge(15+e)])o).
Proof. intro Fit;do 6(destruct bs as[|a bs];[cbn in Fit;lia|cbn[length]in Fit|-*];eapply RadixScatterNextLinearTrace.fire;[destruct a;reflexivity|];clear a);apply halving;lia. Qed.
Lemma traverse {X:Set} bs(o:term symbol X):run(equation(word bs)(c Walk[o]))(2*length bs+1)(equation(c Cloned[word bs])o).
Proof. revert o;induction bs;intro;[apply RadixScatterNextLinearTrace.once;reflexivity|];cbn[length];replace(2*S(length bs)+1)with(S((2*length bs+1)+1))by lia;eapply RadixScatterNextLinearTrace.fire with(g:=equation(word bs)(c Walk[c(Pop a)[o]]));[destruct a;reflexivity|];eapply RadixScatterNextLinearTrace.join;[apply IHbs|apply RadixScatterNextLinearTrace.once;reflexivity]. Qed.
Fixpoint ticks h w:=match h with 0=>2*w+3|S k=>2*ticks k w+3 end.
Theorem tick {X:Set} h bs(o:term symbol X):run(equation(gauge h)(c Tick[word bs;o]))(ticks h(length bs))(equation(c Done[gauge h;word bs])o).
Proof. revert o;induction h;intro o.
 - cbn [ticks];replace(2*length bs+3)with(S((2*length bs+1)+1))by lia;eapply RadixScatterNextLinearTrace.fire;[reflexivity|];eapply RadixScatterNextLinearTrace.join;[apply traverse|apply RadixScatterNextLinearTrace.once;reflexivity].
 - cbn [ticks];replace(2*ticks h(length bs)+3)with(S(ticks h(length bs)+S(ticks h(length bs)+1)))by lia;eapply RadixScatterNextLinearTrace.fire;[reflexivity|];eapply RadixScatterNextLinearTrace.join;[apply IHh|];eapply RadixScatterNextLinearTrace.fire;[reflexivity|];eapply RadixScatterNextLinearTrace.join;[apply IHh|apply RadixScatterNextLinearTrace.once;reflexivity]. Qed.
Lemma elapsed h w:ticks h w+3=2^h*(2*w+6).
Proof. induction h;[cbn;lia|];cbn [ticks];rewrite Nat.pow_succ_r';nia. Qed.
Definition duration q w:=ticks(15+NetBits.exponent q)w.
Lemma enough b q:0<b->(280*100)*((q+1)*NetBits.exponent q)+NetBits.width b q+5<=duration q(NetBits.width b q).
Proof. intro B;set(e:=NetBits.exponent q);pose proof(NetBits.ex_bound q)as[_ Q];pose proof(NetBits.exponent_pos q)as E;fold e in Q,E.
 unfold duration;pose proof(elapsed(15+e)(NetBits.width b q))as T0;rewrite Nat.pow_add_r in T0;change(2^15)with(256*128)in T0;fold e;unfold NetBits.width in T0|-*;fold e in T0|-*.
 assert(BW:e<=b*e)by nia;assert(QW:(q+1)*e<=2^e*(b*e))by(apply Nat.mul_le_mono;lia).
 nia. Qed.
Lemma affordable b q:0<b->duration q(NetBits.width b q)<=(60*100*100)*(b+3)*(Serial.bits b q+1).
Proof. intro B;set(e:=NetBits.exponent q);set(w:=NetBits.width b q);unfold duration;fold e.
 pose proof(elapsed(15+e)w)as T0;rewrite Nat.pow_add_r in T0;change(2^15)with(256*128)in T0.
 pose proof(RadixPaddedGather.power_cover(S q))as Q;change(2^Nat.log2_up(S(S q))<=2*S(S q))in Q;
 replace(S(S q))with(q+2)in Q by lia;change(2^e<=2*(q+2))in Q.
 pose proof(@RadixWork.serial_padding b q B)as P;fold e in P;pose proof(NetBits.exponent_pos q)as E;fold e in E.
 assert(W:w=b*e)by reflexivity;assert(T:2^e*(2*w+6)<=2*(q+2)*(2*w+6))by(apply Nat.mul_le_mono_r,Q).
 assert(BE:b*((q+1)*e)<=b*(2*(Serial.bits b q+1)))by(apply Nat.mul_le_mono_l,P).
 set(k:=2^e)in *;set(a:=Serial.bits b q+1)in *.
 assert(Q2:q+2<=2*(q+1))by lia.
 assert(Qw:(q+2)*w<=2*((q+1)*w))by(replace (2*((q+1)*w)) with ((2*(q+1))*w) by ring;apply Nat.mul_le_mono_r,Q2).
 assert(Qe:(q+1)<=(q+1)*e)by(replace(q+1)with((q+1)*1)at 1 by lia;apply Nat.mul_le_mono_l;lia).
 assert(Qw':(q+1)*w<=2*(b*a))by(rewrite W;replace((q+1)*(b*e))with (b*((q+1)*e)) by ring;replace(2*(b*a))with(b*(2*a))by ring;exact BE).
 assert(C:k*(2*w+6)<=16*(b*a)+48*a).
 { replace(2*(q+2)*(2*w+6))with(4*((q+2)*w)+12*(q+2))in T by ring;lia. }
 replace(256*128*k*(2*w+6))with((256*128)*(k*(2*w+6)))in T0 by ring.
 replace((60*100*100)*(b+3)*a)with((60*100*100)*(b*a)+((60*100*100)*3)*a)by ring.
 eapply Nat.le_trans with(m:=(256*128)*(16*(b*a)+48*a)).
 - eapply Nat.le_trans with(m:=(256*128)*(k*(2*w+6)));[clear -T0;lia|apply Nat.mul_le_mono_l,C].
 - generalize(b*a);intro ba;clear;lia. Qed.
Print Assumptions tick.
Print Assumptions enough.
Print Assumptions affordable.
