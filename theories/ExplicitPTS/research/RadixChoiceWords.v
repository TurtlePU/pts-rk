From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetAdd NetVector RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection RAMPortGraft.
From PTSrk.ExplicitPTS.research Require Import RadixChoicePorts.
From PTSrk.ExplicitPTS.research Require RadixInternNumber RadixBackendWire RadixRAMTrie.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Local Abbreviation path:=(RadixBackendWire.path pos table).
Fixpoint rawword {A:Set} k bs:term label A:=match bs with []=>r(End k)[]|b::tl=>r(Bit k b)[rawword k tl]end.
Definition field {A:Set} f n:term label A:=rawword Field(digits f n).
Definition mw {A:Set} bs:=rename Mem(@RadixRAMTrie.word A bs).
Definition store {A:Set} t:=rename Mem(@RadixRAMTrie.store A t).
Definition val_ {A:Set} p:=rename Mem(@RadixRAMTrie.value A p).
Definition payload {A:Set} i n:term label A:=tr(RadixRAMTrie.Value tag)[mw i;mw n].
Definition advanced (b:bool)bs:=if b then RadixInternNumber.inc bs else bs.
Ltac fire:=apply RadixBackendWire.one,RadixBackendWire.firing;reflexivity.
Ltac step1:=eapply RadixBackendWire.link;[fire|].
Lemma drop_raw {A:Set} k bs(o:term label A):path(equation(rawword k bs)(c Drop[o]))(S(length bs))(S(length bs))(equation(c Dropped[])o).
Proof. destruct k;induction bs;try fire;(eapply RadixBackendWire.step with(v:=1);[apply RadixBackendWire.firing;reflexivity|exact IHbs]). Qed.
Lemma drop_mem {A:Set} bs(o:term label A):path(equation(mw bs)(c Drop[o]))(S(length bs))(S(length bs))(equation(c Dropped[])o).
Proof. induction bs;[fire|eapply RadixBackendWire.step with(v:=1);[apply RadixBackendWire.firing;reflexivity|exact IHbs]]. Qed.
Lemma advance {A:Set} bs:forall carry(o:term label A),path(equation(rawword Field bs)(c(Advance carry)[o]))(1+2*length bs)(1+2*length bs)
 (equation(c Twins[rawword Field(advanced carry bs);mw bs])o).
Proof. induction bs as[|a bs IH];intros carry o;[destruct carry;fire|];replace(1+2*length(a::bs))with(1+((1+2*length bs)+1))by(cbn;lia).
 destruct a,carry;step1;eapply RadixBackendWire.link;[apply IH|fire|apply IH|fire|apply IH|fire|apply IH|fire]. Qed.
Lemma advance_at {A:Set} f n b(o:term label A):S n<2^f->
 path(equation(field f n)(c(Advance b)[o]))(1+2*f)(1+2*f)(equation(c Twins[field f(if b then S n else n);mw(digits f n)])o).
Proof. intro Fit;pose proof(@advance A(digits f n)b o)as P;rewrite digits_length in P;unfold advanced in P;destruct b;[now rewrite RadixInternNumber.inc_digits in P|exact P]. Qed.
Lemma move {A:Set} k bs:forall tail(o:term label A),path(equation(rawword k bs)(c Move[mw tail;o]))(1+2*length bs)(1+2*length bs)(equation(c Moved[mw(bs++tail)])o).
Proof. destruct k;induction bs as[|b bs IH];intros;try fire;(replace(1+2*length(b::bs))with(1+((1+2*length bs)+1))by(cbn;lia);step1;eapply RadixBackendWire.link;[apply IH|fire]). Qed.
Lemma subword {X Y:Set}(f:X->term label Y)bs:sub_term f(rename Mem(@RadixRAMTrie.word X bs))=mw bs.
Proof. induction bs;[reflexivity|change(bit a(sub_term f(rename Mem(@RadixRAMTrie.word X bs)))=bit a(mw bs));now rewrite IHbs]. Qed.
Lemma subvalue {X Y:Set}(f:X->term label Y)p:sub_term f(rename Mem(@RadixRAMTrie.value X p))=val_ p.
Proof. destruct p as[[[s a]e]|];[unfold val_;cbn[RadixRAMTrie.value RadixRAMTrie.payload rename sub_term map];rewrite !subword;reflexivity|reflexivity]. Qed.
Lemma substore {X Y:Set}(f:X->term label Y)t:sub_term f(rename Mem(@RadixRAMTrie.store X t))=store t.
Proof. induction t as[|v|l L r R];[reflexivity|change(tr RadixRAMTrie.Tip[sub_term f(rename Mem(RadixRAMTrie.value(Some v)))]=tr RadixRAMTrie.Tip[val_(Some v)]);now rewrite subvalue|
 change(tr RadixRAMTrie.Pair[sub_term f(rename Mem(RadixRAMTrie.store l));sub_term f(rename Mem(RadixRAMTrie.store r))]=tr RadixRAMTrie.Pair[store l;store r]);now rewrite L,R]. Qed.
Lemma trie_put {A:Set} key tree id extent(o:term label A):RadixRAMTrie.fits(length key)tree->
 path(equation(store tree)(tr RadixRAMTrie.Put[mw key;payload id extent;o]))(3*length key+2)(3*length key+2)
 (equation(tr RadixRAMTrie.Reply[store(RadixRAMTrie.write key((tag,id),extent)tree);val_(RadixRAMTrie.read key tree)])o).
Proof. intro Fit;pose proof(@RadixRAMTrie.write_path unit key tree Fit((tag,id),extent)(var tt))as P.
 pose proof(@RadixBackendWire.transferred _ _ _ _ Mem(fun _:unit=>o)RadixRAMTrie.pos pos RadixRAMTrie.table table (fun _=>eq_refl)mem_table _ _ _ _ P)as Run.
 unfold graft in Run;cbn[place rename sub_graph sub_term map RadixRAMTrie.set_at RadixRAMTrie.reply RadixRAMTrie.payload]in Run.
 rewrite !substore,!subword,subvalue in Run;exact Run. Qed.
Lemma trie_read {A:Set} key tree(o:term label A):RadixRAMTrie.fits(length key)tree->exists d,
 path(equation(store tree)(tr RadixRAMTrie.Read[mw key;o]))d d(equation(tr RadixRAMTrie.Reply[store tree;val_(RadixRAMTrie.read key tree)])o) /\
 d<=3*length key+2*RadixRAMTrie.entry_fee(RadixRAMTrie.read key tree)+8.
Proof. intro Fit;destruct(@RadixRAMTrie.read_path unit key tree Fit(var tt))as[d[P C0]];
 pose proof(@RadixBackendWire.transferred _ _ _ _ Mem(fun _:unit=>o)RadixRAMTrie.pos pos RadixRAMTrie.table table (fun _=>eq_refl)mem_table _ _ _ _ P)as Run.
 unfold graft in Run;cbn[place rename sub_graph sub_term map RadixRAMTrie.get RadixRAMTrie.reply]in Run;rewrite !substore,subword,subvalue in Run;exists d;auto. Qed.
Print Assumptions trie_put.
