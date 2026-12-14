From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetVector RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection RAMPortGraft.
From PTSrk.ExplicitPTS.research Require Import RadixChoiceLookup.
From PTSrk.ExplicitPTS.research Require RadixChoicePorts RadixChoiceWords RadixChoiceIndex RadixBackendWire.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Local Abbreviation run:=(RadixBackendWire.path pos table).
Local Abbreviation W:=RadixChoiceWords.rawword.
Definition rw {A:Set} k bs:=rename Old(@W A k bs).
Definition field {A:Set} f n:=rw(A:=A) RadixChoicePorts.Field(digits f n).
Definition mw {A:Set} bs:=rename Old(@RadixChoiceWords.mw A bs).
Definition val_ {A:Set} p:=rename Old(@RadixChoiceWords.val_ A p).
Definition store {A:Set} t:=rename Old(@RadixChoiceWords.store A t).
Definition key {A:Set} s:=rename Old(@RadixChoiceIndex.key A s).
Definition layout {A:Set} (o:term label A)(t:term RadixChoicePorts.label unit):=sub_term(fun _:unit=>o)(rename Old t).
Lemma raw_eq {A:Set} (o:term label A) k bs:layout o(W k bs)=rw k bs.
Proof. induction bs;[reflexivity|change(node(Old(RadixChoicePorts.Raw(RadixChoicePorts.Bit k a)))[layout o(W k bs)]=node(Old(RadixChoicePorts.Raw(RadixChoicePorts.Bit k a)))[rw k bs]);now rewrite IHbs]. Qed.
Lemma mw_eq {A:Set}(o:term label A) bs:layout o(RadixChoiceWords.mw bs)=mw bs.
Proof. induction bs;[reflexivity|change(node(Old(RadixChoicePorts.Mem(RadixRAMTrie.hd(Digit a))))[layout o(RadixChoiceWords.mw bs)]=
 node(Old(RadixChoicePorts.Mem(RadixRAMTrie.hd(Digit a))))[mw bs]);now rewrite IHbs]. Qed.
Lemma val_eq {A:Set}(o:term label A)p:layout o(RadixChoiceWords.val_ p)=val_ p.
Proof. destruct p as[[[s a]e]|];[change(tr(RadixRAMTrie.Value s)[layout o(RadixChoiceWords.mw a);layout o(RadixChoiceWords.mw e)]=tr(RadixRAMTrie.Value s)[mw a;mw e]);now rewrite !mw_eq|reflexivity]. Qed.
Lemma store_eq {A:Set}(o:term label A)t:layout o(RadixChoiceWords.store t)=store t.
Proof. induction t as[|a|l L r R];[reflexivity|change(tr RadixRAMTrie.Tip[layout o(RadixChoiceWords.val_(Some a))]=tr RadixRAMTrie.Tip[val_(Some a)]);now rewrite val_eq|
 change(tr RadixRAMTrie.Pair[layout o(RadixChoiceWords.store l);layout o(RadixChoiceWords.store r)]=tr RadixRAMTrie.Pair[store l;store r]);now rewrite L,R]. Qed.

Ltac transfer o P Q := pose proof(@RadixBackendWire.transferred _ _ _ _ Old(fun _:unit=>o) RadixChoicePorts.pos pos RadixChoicePorts.table table(fun _=>eq_refl) original _ _ _ _ P)as Q;
 unfold graft in Q;cbn[place sub_graph rename sub_term map RadixChoicePorts.c RadixChoicePorts.tr]in Q;let R:=fresh in let M:=fresh in let V:=fresh in let S:=fresh in
 pose proof(raw_eq o)as R;pose proof(mw_eq o)as M;pose proof(val_eq o)as V;pose proof(store_eq o)as S;
 unfold layout in R,M,V,S;repeat first[rewrite R in Q|rewrite M in Q|rewrite V in Q|rewrite S in Q].
Ltac fire:=apply RadixBackendWire.one,RadixBackendWire.firing;reflexivity.
Ltac step1:=eapply RadixBackendWire.link;[fire|].

Lemma move {A:Set} kind bs tail(o:term label A):run(equation(rw kind bs)(k RadixChoicePorts.Move[mw tail;o]))(1+2*length bs)(1+2*length bs)
 (equation(k RadixChoicePorts.Moved[mw(bs++tail)])o).
Proof. pose proof(@RadixChoiceWords.move unit kind bs tail(var tt))as P;transfer o P Q;exact Q. Qed.

Lemma advance {A:Set} f i(o:term label A):S i<2^f->
 run(equation(field f i)(k(RadixChoicePorts.Advance false)[o]))(1+2*f)(1+2*f)(equation(k RadixChoicePorts.Twins[field f i;mw(digits f i)])o).
Proof. intro I;pose proof(@RadixChoiceWords.advance_at unit f i false(var tt) I)as P;unfold RadixChoiceWords.field in P;transfer o P Q;exact Q. Qed.

Lemma drop {A:Set} f i(o:term label A):run(equation(field f i)(k RadixChoicePorts.Drop[o]))(S f)(S f)(equation(k RadixChoicePorts.Dropped[])o).
Proof. pose proof(@RadixChoiceWords.drop_raw unit RadixChoicePorts.Field(digits f i)(var tt))as P;rewrite digits_length in P;transfer o P Q;exact Q. Qed.

Lemma read {A:Set} addr t(o:term label A):RadixRAMTrie.fits(length addr)t->exists d,
 run(equation(store t)(tr RadixRAMTrie.Read[mw addr;o]))d d(equation(tr RadixRAMTrie.Reply[store t;val_(RadixRAMTrie.read addr t)])o) /\
 d<=3*length addr+2*RadixRAMTrie.entry_fee(RadixRAMTrie.read addr t)+8.
Proof. intro T;destruct(@RadixChoiceWords.trie_read unit addr t(var tt)T)as[d[P C0]];transfer o P Q;exists d;auto. Qed.

Lemma fallback {A:Set} f i l r id extent(o:term label A):RadixRAMTrie.fits f l->
 RadixRAMTrie.read(digits f i)l=Some(RadixChoiceIndex.cell f id extent)->
 exists d,run(base(field f i)(store l)(store r)o)d d(answer false(store l)(store r)(mw(digits f id))(mw(digits f extent))o) /\d<=9*f+14.
Proof. intros L Lookup.
 set(cont:=c BaseKey[store l;store r;o]);pose proof(@move A RadixChoicePorts.Field(digits f i)[]cont)as M;rewrite app_nil_r,digits_length in M.
 destruct(@read A(digits f i)l(c BaseValue[store r;o])ltac:(now rewrite digits_length))as[d[P B]];rewrite Lookup in P,B;cbn[RadixChoiceIndex.cell RadixRAMTrie.entry_fee]in B;rewrite !digits_length in B.
 eexists;split;[eapply RadixBackendWire.link;[exact M|];step1;eapply RadixBackendWire.link;[exact P|];step1;fire|lia]. Qed.

Definition ask {A:Set} f i probe l r(o:term label A):=equation(key probe)(c Select[field f i;store l;store r;o]).
Definition result f id extent := Some(RadixChoiceIndex.cell f id extent).
Theorem query {A:Set} f i probe l r def n hit(o:term label A):
 S i<2^f -> RadixChoiceIndex.valid f(l,r) ->
 RadixRAMTrie.read(digits f i)l=result f def n ->
 (match probe with None=>hit=None|Some x=>length x=f /\RadixRAMTrie.read(RadixChoiceIndex.groupkey f i x)r=
 option_map(fun p=>RadixChoiceIndex.cell f(fst p)(snd p))hit end) ->
 let '(flag,id,len):=match hit with Some(j,e)=>(true,j,e)|None=>(false,def,n)end in
 exists d,run(ask f i probe l r o)d d(answer flag(store l)(store r)(mw(digits f id))(mw(digits f len))o) /\ d<=26*f+38.
Proof. intros I [[L LB][R RB]] D;cbn[fst snd]in L,R;destruct probe as[x|].
 - intros[W E];set(g:=RadixChoiceIndex.groupkey f i x);assert(G:length g=2*f)by(now apply RadixChoiceIndex.group_length).
   set(cont:=c OwnerCopied[rw RadixChoicePorts.KeyWord x;store l;store r;o]).
   pose proof(@advance A f i cont I)as Adv.
   pose proof(@move A RadixChoicePorts.KeyWord x(digits f i)(c GroupKey[field f i;store l;store r;o]))as M;rewrite W in M.
   destruct(@read A g r(c GroupValue[field f i;store l;o])ltac:(now rewrite G))as[d[P B]];fold g in E;rewrite E in P,B;rewrite G in B.
   destruct hit as[[j e]|].
   + cbn[option_map fst snd RadixChoiceIndex.cell RadixRAMTrie.entry_fee]in B;rewrite !digits_length in B.
     pose proof(@drop A f i(c Present[store l;store r;mw(digits f j);mw(digits f e);o]))as Drop.
     eexists;split;[step1;eapply RadixBackendWire.link;[exact Adv|];step1;eapply RadixBackendWire.link;[exact M|];step1;eapply RadixBackendWire.link;[exact P|];
       step1;step1;eapply RadixBackendWire.link;[exact Drop|fire]|lia].
   + cbn[option_map RadixRAMTrie.entry_fee]in B;destruct(@fallback A f i l r def n o L D)as[u[U Bound]].
     eexists;split;[step1;eapply RadixBackendWire.link;[exact Adv|];step1;eapply RadixBackendWire.link;[exact M|];step1;eapply RadixBackendWire.link;[exact P|];step1;step1;exact U|lia].
 - intros ->;destruct(@fallback A f i l r def n o L D)as[u[U Bound]];eexists;split;[step1;exact U|lia].
Qed.
Print Assumptions query.
