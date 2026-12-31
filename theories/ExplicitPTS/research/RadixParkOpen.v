From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection.
From PTSrk.ExplicitPTS.research Require RadixParkPorts.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Section Unseal.
Context {T A:Set}(i:RadixParkPorts.label->T)(pos:T->bool)(rules:T->T->option(graph@{Set Set Set Set} T nat)).
Hypotheses(pol:forall x,pos(i x)=RadixParkPorts.pos x)(hit:forall p n h,RadixParkPorts.table p n=Some h->rules(i p)(i n)=Some(place i h)).
Local Abbreviation wire:=(term T A).
Local Abbreviation run:=(RadixBackendWire.path pos rules).
Definition s x(ts:list wire):=node(i(RadixParkPorts.S x))ts.
Definition c x(ts:list wire):=node(i(RadixParkPorts.C x))ts.
Definition pair x y:=s RadixParkPorts.GarbagePair[x;y].
Fixpoint key bs:=match bs with []=>s RadixParkPorts.KeyEnd[]|b::tl=>s(RadixParkPorts.KeyBit b)[key tl]end.
Fixpoint mem bs:=match bs with []=>s RadixParkPorts.MemEnd[]|b::tl=>s(RadixParkPorts.MemBit b)[mem tl]end.
Ltac fire:=apply RadixBackendWire.one,RadixBackendWire.firing;cbn[c s encounter];rewrite !pol;cbn[RadixParkPorts.pos];erewrite hit by reflexivity;cbn[option_map place sub_graph sub_term rename RadixParkPorts.c RadixParkPorts.s RadixParkPorts.v RadixParkPorts.pair map app load nth];reflexivity.
Ltac step1:=eapply RadixBackendWire.link;[fire|].
Lemma read_key bs:forall o,run(equation(key bs)(c RadixParkPorts.ReadKey[o]))(1+2*length bs)(1+2*length bs)(equation(c RadixParkPorts.Got[mem bs])o).
Proof. induction bs;intro o;[cbn[key mem];fire|replace(1+2*length(a::bs))with(1+((1+2*length bs)+1))by(cbn;lia);cbn[key mem];step1;eapply RadixBackendWire.link;[apply IHbs|fire]]. Qed.
Record source:=Source{program:wire;package:wire;coordinate:wire;rank_bits:wire;original:wire;extent:wire;capacity:wire;tokens:wire;marker_bounds:wire;row_end:wire;low:wire;high:wire;
 origin_db:wire;origin_rows:wire;position_db:wire;flags:wire;interner:wire;roots:wire;zero:wire;bounds:wire;count:wire;marks:wire;bank:wire;pool:wire;assoc:wire;out:wire}.
Definition saved d:=s RadixParkPorts.Saved[pool d;assoc d;out d].
Definition stored d:=s RadixParkPorts.Stored[origin_db d;origin_rows d;position_db d;flags d;interner d;roots d;zero d;bounds d;count d;s RadixParkPorts.Park[marks d;bank d;saved d]].
Definition socket d bs owner total left right gauge:=equation(s RadixParkPorts.Indexed[owner;total;left;right;s RadixParkPorts.Shelf[program d;package d;coordinate d;rank_bits d;original d;extent d;capacity d;tokens d;s RadixParkPorts.Row[key bs;marker_bounds d;row_end d];low d;high d;stored d;gauge]])(s RadixParkPorts.Next[]).
Definition front d:=c RadixParkPorts.Front[program d;coordinate d;rank_bits d;tokens d].
Definition first d owner total:=pair(package d)(pair(original d)(pair(extent d)(pair(capacity d)(pair(low d)(pair(high d)(pair owner total)))))).
Definition archive d owner total:=pair(origin_rows d)(pair(flags d)(pair(interner d)(pair(roots d)(pair(zero d)(pair(bounds d)(pair(count d)(pair(marker_bounds d)(pair(row_end d)(first d owner total))))))))).
Definition opened d bs owner total left right gauge:=equation(c RadixParkPorts.Primed[bank d;marks d;origin_db d;position_db d;pool d;c RadixParkPorts.Past[left;right;gauge;mem bs];front d;c RadixParkPorts.Resume[archive d owner total;assoc d;out d;s RadixParkPorts.MemEnd[]]])(c RadixParkPorts.Begin[]).
Theorem unseal d bs owner total left right gauge:run(socket d bs owner total left right gauge)(8+2*length bs)(8+2*length bs)(opened d bs owner total left right gauge).
Proof. replace(8+2*length bs)with(1+(1+(1+((1+2*length bs)+(1+(1+(1+1)))))))by lia;
 unfold socket,stored,saved;step1;step1;step1;eapply RadixBackendWire.link;[apply read_key|];step1;step1;step1;fire. Qed.
End Unseal.
Print Assumptions unseal.
