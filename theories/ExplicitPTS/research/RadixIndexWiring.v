From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetVector RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection RAMPortGraft.
From PTSrk.ExplicitPTS.research Require RadixIndexBoot.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Section Ground.
Context {S A B:Set}(j:RadixChoicePorts.label->S)(bind:A->term S B).
Local Abbreviation mt:=(fun t=>sub_term bind(rename j t)).
Lemma rawword k bs:mt(@RadixChoiceWords.rawword A k bs)=rename j(@RadixChoiceWords.rawword B k bs).
Proof. induction bs;[reflexivity|cbn[RadixChoiceWords.rawword RadixChoicePorts.r rename sub_term map];now rewrite IHbs]. Qed.
Lemma key k:mt(@RadixChoiceIndex.key A k)=rename j(@RadixChoiceIndex.key B k).
Proof. destruct k;[cbn[RadixChoiceIndex.key RadixChoicePorts.r rename sub_term map];now rewrite rawword|reflexivity]. Qed.
Lemma rows f xs:mt(@RadixChoiceIndex.rows A f xs)=rename j(@RadixChoiceIndex.rows B f xs).
Proof. induction xs as[|[k n]xs IH];[reflexivity|cbn[RadixChoiceIndex.rows RadixChoicePorts.r rename sub_term map];unfold RadixChoiceWords.field;now rewrite key,rawword,IH]. Qed.
Lemma owners f xs:mt(@RadixChoiceBuild.owners A f xs)=rename j(@RadixChoiceBuild.owners B f xs).
Proof. induction xs as[|[[p e]rs]xs IH];[reflexivity|cbn[RadixChoiceBuild.owners RadixChoicePorts.r rename sub_term map];unfold RadixChoiceWords.field;now rewrite !rawword,rows,IH]. Qed.
Lemma mword bs:mt(@RadixChoiceWords.mw A bs)=rename j(@RadixChoiceWords.mw B bs).
Proof. induction bs;[reflexivity|change(node(j(RadixChoicePorts.Mem(RadixRAMTrie.hd(NetWords.Digit a))))[mt(@RadixChoiceWords.mw A bs)]=node(j(RadixChoicePorts.Mem(RadixRAMTrie.hd(NetWords.Digit a))))[rename j(@RadixChoiceWords.mw B bs)]);cbv beta in *;congruence]. Qed.
Lemma store t:mt(@RadixChoiceWords.store A t)=rename j(@RadixChoiceWords.store B t).
Proof. induction t as[|[[s x]y]|l L r R];[reflexivity| |].
 - lazymatch goal with |- _ = ?rhs=>change(node(j(RadixChoicePorts.Mem(RadixRAMTrie.New RadixRAMTrie.Tip)))[node(j(RadixChoicePorts.Mem(RadixRAMTrie.New(RadixRAMTrie.Value s))))[mt(@RadixChoiceWords.mw A x);mt(@RadixChoiceWords.mw A y)]]=rhs)end;cbv beta;rewrite !mword;reflexivity.
 - lazymatch goal with |- _ = ?rhs=>change(node(j(RadixChoicePorts.Mem(RadixRAMTrie.New RadixRAMTrie.Pair)))[mt(@RadixChoiceWords.store A l);mt(@RadixChoiceWords.store A r)]=rhs)end;cbv beta in *;rewrite L,R;reflexivity. Qed.
End Ground.
Section Host.
Context {S:Set}(i:RadixIndexSocket.label->S)(pos:S->bool)(rules:S->S->option(graph@{Set Set Set Set} S nat)).
Hypotheses(pol:forall x,pos(i x)=RadixIndexSocket.pos x)(local:forall p n h,RadixIndexSocket.table p n=Some h->rules(i p)(i n)=Some(place i h)).
Local Abbreviation wire:=(term S unit).
Definition retained:=(list wire).
Definition template:=@RadixIndexBoot.Keep nat (var 0)(var 1)(var 2)(var 3)(var 4)(var 5)(var 6)(var 7)(var 8)(var 9)(var 10)(var 11).
Definition choice x:=i(RadixIndexSocket.choice x).
Definition c x(ts:list wire):=node(i(RadixIndexSocket.C x))ts.
Definition field f n:=rename choice(@RadixChoiceWords.field unit f n).
Definition word bs:=rename choice(@RadixChoiceWords.mw unit bs).
Definition store_ t:=rename choice(@RadixChoiceWords.store unit t).
Definition dirs f xs:=rename choice(@RadixChoiceBuild.owners unit f xs).
Definition arg(data:retained)n:=nth n data(var tt).
Definition input data f xs:=let z:=arg data in equation(c RadixIndexSocket.Resources[z 0;z 1;z 2;z 3;z 4;dirs f xs;z 5;field f 0;z 6;z 7;z 8;z 9;z 10;z 11])(c RadixIndexSocket.Advance[]).
Definition shelf data f:=let z:=arg data in c RadixIndexSocket.Shelf[z 0;z 1;z 2;z 3;z 4;z 5;z 6;z 7;z 8;z 9;z 10;z 11;word(digits f 0)].
Definition result data f xs:=let db:=RadixChoicePresence.db f xs in equation(c RadixIndexSocket.Indexed[field f(length xs);field f(RadixChoiceBuild.mass xs);store_(fst db);store_(snd db);shelf data f])(c RadixIndexSocket.Next[]).
Theorem build data f xs:Forall(RadixChoiceBuild.width_ok f)xs->length xs<2^f->RadixChoiceBuild.mass xs<2^f->1<2^f->exists d,
 RadixBackendWire.path pos rules(input data f xs)d d(result data f xs) /\RadixChoiceIndex.valid f(RadixChoicePresence.db f xs) /\
 d<=(16*f+20)*RadixChoiceBuild.mass xs+(5*f+13)*length xs+6*f+10.
Proof. intros W I J F;destruct(@RadixIndexBoot.build nat 0 template f xs W I J F)as[d[P[V Z]]].
 pose proof(@RadixPortUnion.grafted _ _ _ _ i(arg data)RadixIndexSocket.pos pos RadixIndexSocket.table rules pol local _ _ _ _ P)as Run.
 unfold RadixIndexBoot.input,RadixIndexBoot.indexed,RadixIndexBoot.shelf,RadixIndexBoot.field,RadixIndexBoot.dirs,RadixIndexBoot.store,RadixIndexBoot.mword in Run;
 cbn[template RadixIndexBoot.program RadixIndexBoot.package RadixIndexBoot.coordinate RadixIndexBoot.rank_bits RadixIndexBoot.original_size RadixIndexBoot.token_count RadixIndexBoot.capacity RadixIndexBoot.tokens RadixIndexBoot.marker RadixIndexBoot.low RadixIndexBoot.high RadixIndexBoot.saved RadixIndexSocket.c graft place sub_graph rename sub_term map]in Run;
 rewrite !rename_twice in Run;unfold RadixChoiceWords.field in Run;rewrite !rawword,!store,!owners,!mword in Run;exists d;auto. Qed.
End Host.
Print Assumptions build.
