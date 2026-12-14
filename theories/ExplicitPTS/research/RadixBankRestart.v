From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetAdd NetVector PRAMNames Intervals CompactScope CompactRecords RecordCodec PRAMPortData RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection RAMPortGraft.
From PTSrk.ExplicitPTS.research Require RadixBackendRelocate RadixGroundPorts RadixPortUnion.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Definition gate {A:Set} mode(t o:term RadixBackendRelocate.label A):=match RadixBackendRelocate.bank mode NetWords.Nil o in graph _ X return term RadixBackendRelocate.label X->graph RadixBackendRelocate.label X with
 |equation(node r _)k=>fun t=>equation(node r[t])k|_=>fun _=>empty end t.
Lemma raw {A:Set} mode t(o:term RadixBackendRelocate.label A):gate mode(RadixBackendRelocate.source t)o=RadixBackendRelocate.bank mode t o.
Proof. unfold gate,RadixBackendRelocate.bank,RadixBackendSyntax.bank,RadixBackendScope.bank,graft;
 cbn[place sub_graph rename sub_term map];rewrite RadixBackendSyntax.source_sub,RadixBackendRelocate.rehome_source;reflexivity. Qed.
Lemma literal {A:Set} t:names(@RadixBackendRelocate.source A t)=[].
Proof. unfold RadixBackendRelocate.source;induction t;cbn[datum names flat_map];rewrite ?IHt,?IHt1,?IHt2,?IHt3;reflexivity. Qed.
Lemma word {A:Set} bs:names(@RadixBackendSyntax.word A bs)=[].
Proof. induction bs;[reflexivity|change(names(@RadixBackendSyntax.word A bs)++[]= []);now rewrite IHbs]. Qed.
Lemma syntax {A:Set} t x:RadixBackendSyntax.represents(A:=A)t x->names t=[].
Proof. induction 1;cbn[RadixBackendSyntax.make names flat_map];rewrite word;repeat match goal with H:names _=[]|-_=>rewrite H end;reflexivity. Qed.
Section Host.
Context {S:Set}(i:RadixBackendRelocate.label->S)(pos:S->bool)(rules:S->S->option(graph@{Set Set Set Set} S nat)).
Hypotheses(pol:forall x,pos(i x)=RadixBackendRelocate.pos x)(hit:forall p n h,RadixBackendRelocate.table p n=Some h->rules(i p)(i n)=Some(place i h)).
Local Abbreviation wire:=(term S unit).
Definition load {A:Set} mode(t o:term S A):=graft i(fun n:bool=>if n then t else o)(gate mode(var true)(var false)).
Lemma incoming mode t(o:wire):graft i(fun _:unit=>o)(RadixBackendRelocate.bank mode t(var tt))=load mode(rename i(RadixBackendRelocate.source t))o.
Proof. rewrite <-raw;unfold load,gate,RadixBackendRelocate.bank,RadixBackendSyntax.bank,RadixBackendScope.bank,graft;cbn[place sub_graph rename sub_term map];rewrite RadixGroundPorts.inert by apply literal;reflexivity. Qed.
Definition output pt t(o:wire):=equation(node(i(RadixBackendRelocate.New(RadixBackendRelocate.Ready false)))[rename(fun x=>i(RadixBackendRelocate.Old x))pt;
 node(i(RadixBackendRelocate.New RadixBackendRelocate.Base))[];rename i(@RadixBackendRelocate.source unit t)])o.
Theorem compact w ws lib t(o:wire):length ws<2^w->Forall(fun x:list bool=>length x=w)ws->NetWords.regular(Nat.log2_up(length ws))t->
 NetWords.words t=map NetBits.stream ws++repeat NetWords.Blank(2^Nat.log2_up(length ws)-length ws)->RadixBackendScope.accepted false ws=true->CompactRecords.parse(records(map number ws))=Some lib->
 exists pt d,RadixBackendSyntax.represents pt(CompactRecords.library_node lib) /\RadixBackendSyntax.width_ok w pt /\RadixBackendWire.path pos rules(load false(rename i(RadixBackendRelocate.source t))o)d d(output pt t o) /\d<=667*(length ws+1)*(w+1).
Proof. intros Q W R B OK Parse;destruct(@RadixBackendRelocate.connected_relocation_width unit false w ws t(var tt)Q W R B)as[g[d[P[C D]]]].
 unfold RadixBackendRelocate.width_outcome in C;rewrite OK in C;destruct C as[x[pt[n[[lib'[Pr[-> ->]]][Rep[Fit ->]]]]]];assert(lib'=lib)by congruence;subst lib'.
 pose proof(@RadixPortUnion.grafted _ _ _ _ i(fun _:unit=>o)RadixBackendRelocate.pos pos RadixBackendRelocate.table rules pol hit _ _ _ _ P)as Run;rewrite incoming in Run;
 unfold RadixBackendRelocate.ready,graft in Run;cbn[place sub_graph rename sub_term map RadixBackendRelocate.marks]in Run;rewrite rename_twice in Run;
 rewrite !RadixGroundPorts.inert in Run by first[apply literal|exact(syntax Rep)];exists pt,d;auto. Qed.
End Host.
Print Assumptions compact.
