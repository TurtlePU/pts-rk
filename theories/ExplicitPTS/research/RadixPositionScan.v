From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetAdd NetVector PRAMPortData RAMPortGraph RAMPortTrace RAMPortFusion RAMPortAlgebra RAMPortInjection RAMPortGraft.
From PTSrk.ExplicitPTS.research Require Import RadixPositionPorts.
From PTSrk.ExplicitPTS.research Require RadixPositionTable.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Module R:=RadixPositionTable.
Fixpoint word {A:Set} k bs:term label A:=match bs with []=>old(End k)[]|b::tl=>old(Bit k b)[word k tl]end.
Definition memword {A:Set} bs:term label A:=rename Mem(T.word bs).
Definition val_ {A:Set} a:term label A:=rename Mem(T.value a).
Definition store {A:Set} a:term label A:=rename Mem(T.store a).
Definition pad (extend:bool)(bs:list bool):=if extend then bs++[false;false]else bs.
Ltac fire:=apply W.one,W.firing;reflexivity.
Ltac step1:=eapply W.link;[fire|].
Lemma copy {A:Set} k bs:forall pad0(o:term label A),W.path pos table(equation(word k bs)(c(Copy pad0)[o]))(1+2*length bs)(1+2*length bs)
 (equation(c Twin[word k bs;memword(pad pad0 bs)])o).
Proof. induction bs as[|b bs IH];intros;[destruct k,pad0;fire|].
 replace(1+2*length(b::bs))with(1+((1+2*length bs)+1))by(cbn;lia).
 destruct k,pad0;(step1;eapply W.link;[apply IH|fire]).
Qed.
Lemma ground_word {A B:Set} bs(f:A->term label B):sub_term f(rename Mem(@T.word A bs))=memword bs.
Proof. induction bs;[reflexivity|change(mb a(sub_term f(rename Mem(T.word bs)))=mb a(memword bs));now rewrite IHbs]. Qed.
Lemma ground_value {A B:Set} a(f:A->term label B):sub_term f(rename Mem(@T.value A a))=val_ a.
Proof. destruct a as[[[s k]e]|];[unfold val_;cbn[T.value T.payload rename sub_term map];rewrite !ground_word|];reflexivity. Qed.
Lemma ground_store {A B:Set} t(f:A->term label B):sub_term f(rename Mem(@T.store A t))=store t.
Proof. induction t;[reflexivity|change(m T.Tip[sub_term f(rename Mem(T.value(Some v)))]=m T.Tip[val_(Some v)]);now rewrite ground_value|
 change(m T.Pair[sub_term f(rename Mem(T.store t1));sub_term f(rename Mem(T.store t2))]=m T.Pair[store t1;store t2]);now rewrite IHt1,IHt2]. Qed.
Lemma write {A:Set} k t v(o:term label A):T.fits(length k)t->W.path pos table(equation(store t)(m T.Put[memword k;val_(Some v);o]))(3*length k+2)(3*length k+2)
 (equation(m T.Reply[store(T.write k v t);val_(T.read k t)])o).
Proof. intro Fit;pose proof(@T.write_path unit k t Fit v(var tt))as P0;
 pose proof(@W.transferred _ _ _ _ Mem(fun _:unit=>o)T.pos pos T.table table(fun _=>eq_refl)mem_table _ _ _ _ P0)as Run.
 change(@T.payload unit v)with(@T.value unit(Some v))in Run;
 cbn [T.set_at T.reply graft place rename sub_graph sub_term map]in Run;now rewrite !ground_store,!ground_value,ground_word in Run. Qed.
Lemma read {A:Set} k t (o:term label A):T.fits(length k)t->exists d,W.path pos table(equation(store t)(m T.Read[memword k;o]))d d
 (equation(m T.Reply[store t;val_(T.read k t)])o)/\d<=3*length k+2*T.entry_fee(T.read k t)+8.
Proof. intro Fit;destruct(@T.read_path unit k t Fit(var tt))as[d[P0 Bound]];exists d;split;[|assumption].
 pose proof(@W.transferred _ _ _ _ Mem(fun _:unit=>o)T.pos pos T.table table(fun _=>eq_refl)mem_table _ _ _ _ P0)as Run.
 cbn [T.get T.reply graft place rename sub_graph sub_term map]in Run;now rewrite !ground_store,!ground_value,ground_word in Run. Qed.
Fixpoint ids {A:Set}(xs:list R.entry):term label A:=match xs with []=>old Nil[]|z::tl=>old Cons[word Span(R.name z);ids tl]end.
Fixpoint spans {A:Set}(xs:list R.entry):term label A:=match xs with []=>old Nil[]|z::tl=>old Range[word Span(R.start z);word Span(R.finish z);spans tl]end.
Fixpoint flags {A:Set}(xs:list R.entry):term label A:=match xs with []=>old SrcNil[]|z::tl=>old(Flag(R.closed0 z))[flags tl]end.
Definition begin {A:Set} xs t(o:term label A):=zip(ids xs)(spans xs)(flags xs)(store t)o.
Definition done_ {A:Set} xs t(o:term label A):=equation(c Built[store t;ids xs;spans xs;flags xs])o.
Definition frame {A:Set} z(o:term label A):=c(Frame(R.closed0 z))[word Span(R.name z);word Span(R.start z);word Span(R.finish z);o].
Definition full h (z:R.entry):=length(R.start z)=h /\length(R.finish z)=h /\length(R.name z)=h.
Theorem insert {A:Set} h z xs t(o:term label A):full h z->T.fits h t->T.read(R.start z)t=None->
 exists d,W.path pos table(begin(z::xs)t o)d d(begin xs(T.write(R.start z)(R.value z)t)(frame z o)) /\ d<=9*h+15.
Proof. destruct z as[[p e][id z]];intros[P[E I]] Fit Empty;cbn [R.start R.name R.finish R.closed0 fst snd]in *;set(kont:=c Stored[ids xs;spans xs;flags xs;frame(p,e,(id,z))o]).
 pose proof(@write A p t(R.value(p,e,(id,z)))kont ltac:(now rewrite P))as Put;rewrite Empty in Put.
 unfold kont in Put;eexists;split.
 - step1;step1;step1;eapply W.link;[apply(@copy A Span id false)|];step1;eapply W.link;[apply(@copy A Span p false)|];step1;eapply W.link;[apply(@copy A Span e false)|];step1;eapply W.link;[exact Put|];step1;fire.
 - lia. Qed.
Theorem build {A:Set} h xs:Forall(full h)xs->NoDup(R.keys xs)->forall t(o:term label A),T.fits h t->
 (forall k,In k(R.keys xs)->T.read k t=None)->exists d,W.path pos table(begin xs t o)d d(done_ xs(R.fill xs t)o) /\ d<=(9*h+16)*length xs+3.
Proof. induction xs as[|z xs IH];intros All N t o Fit Free.
 - eexists;split;[step1;step1;fire|cbn;lia].
 - inversion All as[|? ? Width Tail];subst;inversion N as[|? ? Fresh ND];subst.
   destruct(@insert A h z xs t o Width Fit(Free _ (or_introl eq_refl)))as[d[Step C]].
   destruct Width as[K [E I]];assert(New:T.fits h(T.write(R.start z)(R.value z)t))by(rewrite <-K in *;apply T.update_shape,Fit).
   assert(Rest:forall k,In k(R.keys xs)->T.read k(T.write(R.start z)(R.value z)t)=None).
   { intros k In0;assert(L:length k=h).
     { apply in_map_iff in In0 as[q[<- At]];apply(proj1(Forall_forall _ _)Tail)in At;exact(proj1 At). }
     rewrite T.read_write by (rewrite K;auto);destruct(list_eq_dec Bool.bool_dec(R.start z)k)as[<-|Ne];[contradiction|apply Free;right;exact In0]. }
   destruct(IH Tail ND _ (frame z o)New Rest)as[d2[Build C2]].
   exists(d+(d2+1));split;[eapply W.link;[exact Step|];eapply W.link;[exact Build|fire]|cbn[length];nia].
Qed.
Print Assumptions build.
Fixpoint directory {A:Set} w ds:term label A:=match ds with []=>old DirEnd[]|z::tl=>old DirRow[word Dir(R.raw_key w z);word Dir(digits w(snd z));directory w tl]end.
Definition dframe {A:Set} w z(o:term label A):=c DFrame[word Dir(R.raw_key w z);word Dir(digits w(snd z));o].
Definition dbegin {A:Set} w ds t(o:term label A):=mapdir(directory w ds)(store t)o.
Definition ddone {A:Set} w ds t(o:term label A):=equation(c DirBuilt[store t;directory w ds])o.
Lemma raw_insert {A:Set} w z xs t(o:term label A):T.fits w t->T.read(R.raw_key w z)t=None->
 exists d,W.path pos table(dbegin w(z::xs)t o)d d(dbegin w xs(T.write(R.raw_key w z)(R.raw_value w z)t)(dframe w z o)) /\ d<=9*w+13.
Proof. intros Fit None0;set(kont:=c DStored[directory w xs;dframe w z o]).
 assert(L:length(R.raw_key w z)=w)by apply digits_length;assert(E:length(digits w(snd z))=w)by apply digits_length.
 pose proof(@write A(R.raw_key w z)t(R.raw_value w z)kont ltac:(now rewrite L))as Put;rewrite None0 in Put;unfold kont in Put.
 eexists;split;[step1;eapply W.link;[apply(@copy A Dir(R.raw_key w z)false)|];step1;eapply W.link;[apply(@copy A Dir(digits w(snd z))true)|];step1;
 eapply W.link;[apply(@copy A Dir(digits w(snd z))true)|];step1;eapply W.link;[exact Put|];step1;fire|lia].
Qed.
Theorem source_directory {A:Set} w ds:NoDup(map(R.raw_key w)ds)->forall t(o:term label A),T.fits w t->
 (forall k,In k(map(R.raw_key w)ds)->T.read k t=None)->exists d,W.path pos table(dbegin w ds t o)d d(ddone w ds(R.raw_fill w ds t)o) /\ d<=(9*w+14)*length ds+1.
Proof. induction ds as[|z ds IH];intros N t o Fit Free;[exists 1;split;[fire|cbn;lia]|].
 inversion N as[|? ? Fresh ND];subst;destruct(@raw_insert A w z ds t o Fit(Free _ (or_introl eq_refl)))as[d[Step C]].
 assert(K:length(R.raw_key w z)=w)by apply digits_length;assert(New:T.fits w(T.write(R.raw_key w z)(R.raw_value w z)t))by(pose proof(@T.update_shape (R.raw_key w z)(R.raw_value w z)t ltac:(now rewrite K))as Valid;now rewrite K in Valid).
 assert(Rest:forall k,In k(map(R.raw_key w)ds)->T.read k(T.write(R.raw_key w z)(R.raw_value w z)t)=None).
 { intros k In0;assert(L:length k=w)by(apply in_map_iff in In0 as[q[<- At]];apply digits_length).
   rewrite T.read_write by (rewrite K;auto);destruct(list_eq_dec Bool.bool_dec(R.raw_key w z)k)as[<-|Ne];[contradiction|apply Free;right;exact In0]. }
 destruct(IH ND _ (dframe w z o)New Rest)as[d2[Go C2]].
 exists(d+(d2+1));split;[eapply W.link;[exact Step|];eapply W.link;[exact Go|fire]|cbn[length];nia]. Qed.
Definition query {A:Set} key origin table0(o:term label A):=equation(store origin)(m T.Read[memword key;c Resolve[store table0;o]]).
Definition found {A:Set} origin slots x(o:term label A):=equation(c(Found(R.closed0 x))[store origin;store slots;memword(R.start x);memword(R.name x);memword(R.finish x)])o.
Theorem argument_read {A:Set} k origin slots x(o:term label A):T.fits(length k)origin->T.fits(length(R.start x))slots->
 T.read k origin=Some(tag false,R.start x,R.start x)->T.read(R.start x)slots=Some(R.value x)->
 exists d,W.path pos table(query k origin slots o)d d(found origin slots x o) /\d<=3*length k+7*length(R.start x)+2*(length(R.name x)+length(R.finish x))+20.
Proof. intros O S Or Pos;destruct(@read A k origin(c Resolve[store slots;o])O)as[d[A0 Ca]];rewrite Or in A0,Ca.
 destruct(@read A(R.start x)slots(c Receive[store origin;memword(R.start x);o])S)as[e[B0 Cb]];rewrite Pos in B0,Cb.
 exists(d+(1+(1+(e+(1+1)))));split;[eapply W.link;[exact A0|];step1;step1;eapply W.link;[exact B0|];step1;fire|destruct x as[[p q][i z]];cbn[T.entry_fee R.value R.start R.finish R.name R.closed0 fst snd]in *;lia].
Qed.
Print Assumptions argument_read.
Print Assumptions source_directory.
