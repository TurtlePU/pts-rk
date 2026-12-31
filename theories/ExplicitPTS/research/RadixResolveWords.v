From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetAdd NetVector RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection RAMPortGraft.
From PTSrk.ExplicitPTS.research Require Import RadixResolvePorts.
From PTSrk.ExplicitPTS.research Require RadixChoiceQuery RadixBackendWire.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Local Abbreviation run:=(RadixBackendWire.path pos table).
Fixpoint word {A:Set} k bs:term label A:=match bs with []=>node(end_ k)[]|b::tl=>node(digit k b)[word k tl]end.
Definition num {A:Set} k f n:=@word A k(digits f n).
Definition memory {A:Set} t:=rename Old(@RadixChoiceQuery.store A t).
Ltac fire:=apply RadixBackendWire.one,RadixBackendWire.firing;reflexivity.
Ltac step1:=eapply RadixBackendWire.link;[fire|].
Lemma copy {A:Set} x y bs:forall(o:term label A),run(equation(word Mem bs)(c(Copy x y)[o]))(1+2*length bs)(1+2*length bs)(equation(c Twins[word x bs;word y bs])o).
Proof. induction bs;intros;[fire|replace(1+2*length(a::bs))with(1+((1+2*length bs)+1))by(cbn;lia);step1;eapply RadixBackendWire.link;[apply IHbs|fire]]. Qed.
Lemma cast {A:Set} bs:forall(o:term label A),run(equation(word Mem bs)(c Cast[o]))(1+2*length bs)(1+2*length bs)(equation(c Casted[word Field bs])o).
Proof. induction bs;intros;[fire|replace(1+2*length(a::bs))with(1+((1+2*length bs)+1))by(cbn;lia);step1;eapply RadixBackendWire.link;[apply IHbs|fire]]. Qed.
Lemma guard_made {A:Set} f:forall b(o:term label A),run(equation(num Mem f 0)(c(MakeGuard b)[o]))(1+2*f)(1+2*f)
 (equation(c Made[num Mem f 0;num Mem f 0;num Mem f(if b then 0 else 1)])o).
Proof. induction f;intros b o;[destruct b;fire|replace(1+2*S f)with(1+((1+2*f)+1))by lia;step1;eapply RadixBackendWire.link;[apply(IHf true)|destruct b;fire]]. Qed.
Lemma erased {A:Set} bs(o:term label A):run(drop(word Mem bs)o)(S(length bs))(S(length bs))(equation(node(Old(RadixChoiceLookup.Old(RadixChoicePorts.C RadixChoicePorts.Dropped)))[])o).
Proof. induction bs;[fire|eapply RadixBackendWire.step with(v:=1);[apply RadixBackendWire.firing;reflexivity|exact IHbs]]. Qed.

Definition plugged {A:Set}(o:term label A)(t:term RadixChoiceLookup.label unit):=sub_term(fun _:unit=>o)(rename Old t).
Lemma word_mem {A:Set}(o:term label A)bs:plugged o(RadixChoiceQuery.mw bs)=word Mem bs.
Proof. induction bs;[reflexivity|change(node(digit Mem a)[plugged o(RadixChoiceQuery.mw bs)]=node(digit Mem a)[word Mem bs]);now rewrite IHbs]. Qed.
Lemma word_raw {A:Set}(o:term label A)k bs:plugged o(RadixChoiceQuery.rw k bs)=word(match k with RadixChoicePorts.KeyWord=>Key|RadixChoicePorts.Field=>Field end)bs.
Proof. induction bs;[destruct k;reflexivity|destruct k;
 lazymatch type of IHbs with ?l = word ?k0 bs=>change(node(digit k0 a)[l]=node(digit k0 a)[word k0 bs])end;now rewrite IHbs]. Qed.
Lemma plain_mem {A:Set}bs:rename Old(@RadixChoiceQuery.mw A bs)=word Mem bs.
Proof. induction bs;[reflexivity|change(node(digit Mem a)[rename Old(@RadixChoiceQuery.mw A bs)]=node(digit Mem a)[word Mem bs]);now rewrite IHbs]. Qed.
Lemma tree_val {A:Set}(o:term label A)p:plugged o(RadixChoiceQuery.val_ p)=rename Old(@RadixChoiceQuery.val_ A p).
Proof. destruct p as[[[s a]e]|];[change(node(Old(RadixChoiceLookup.Old(RadixChoicePorts.Mem(RadixRAMTrie.New(RadixRAMTrie.Value s)))))[plugged o(RadixChoiceQuery.mw a);plugged o(RadixChoiceQuery.mw e)]=node(Old(RadixChoiceLookup.Old(RadixChoicePorts.Mem(RadixRAMTrie.New(RadixRAMTrie.Value s)))))[rename Old(@RadixChoiceQuery.mw A a);rename Old(@RadixChoiceQuery.mw A e)]);now rewrite !word_mem,!plain_mem|reflexivity]. Qed.
Lemma tree_store {A:Set}(o:term label A)t:plugged o(RadixChoiceQuery.store t)=memory t.
Proof. induction t as[|a|l L r R];[reflexivity|lazymatch goal with |- _ = ?rhs=>change(node(Old(RadixChoiceLookup.Old(RadixChoicePorts.Mem(RadixRAMTrie.New RadixRAMTrie.Tip))))[plugged o(RadixChoiceQuery.val_(Some a))]=rhs)end;rewrite tree_val;reflexivity|
 lazymatch goal with |- _ = ?rhs=>change(node(Old(RadixChoiceLookup.Old(RadixChoicePorts.Mem(RadixRAMTrie.New RadixRAMTrie.Pair))))[plugged o(RadixChoiceQuery.store l);plugged o(RadixChoiceQuery.store r)]=rhs)end;rewrite L,R;reflexivity]. Qed.

Record pick:=Pick{default:nat*nat;group:option(nat*nat)}.
Definition hit p:=match group p with Some _=>true|None=>false end.
Definition value p:=match group p with Some z=>z|None=>default p end.
Definition denotes f l r i key p:=
 RadixRAMTrie.read(digits f i)l=Some(RadixChoiceIndex.cell f(fst(default p))(snd(default p))) /\
 length key=f /\RadixRAMTrie.read(RadixChoiceIndex.groupkey f i key)r=option_map(fun z=>RadixChoiceIndex.cell f(fst z)(snd z))(group p).
Definition reply {A:Set} f l r p(o:term label A):=equation(node(Old(RadixChoiceLookup.C(RadixChoiceLookup.Answer(hit p))))[memory l;memory r;num Mem f(fst(value p));num Mem f(snd(value p))])o.
Lemma query {A:Set} f i key l r p(o:term label A):S i<2^f->RadixChoiceIndex.valid f(l,r)->denotes f l r i key p->
 exists d,run(ask(word Key key)(num Field f i)(memory l)(memory r)o)d d(reply f l r p o) /\ d<=26*f+38.
Proof. destruct p as[[id n]g];intros I V [D[W E]];cbn[default group fst snd]in D,E;
 pose proof(@RadixChoiceQuery.query unit f i(Some key)l r id n g(var tt) I V D(conj W E))as G;
 destruct g as[[j e]|];destruct G as[d[P B]];pose proof(@RadixBackendWire.transferred _ _ _ _ Old(fun _:unit=>o)RadixChoiceLookup.pos pos RadixChoiceLookup.table table(fun _=>eq_refl)original _ _ _ _ P)as T;
 unfold RadixChoiceQuery.ask,RadixChoiceQuery.field,RadixChoiceLookup.answer in T;unfold graft in T;cbn[place sub_graph rename sub_term map RadixChoiceLookup.c]in T;
 pose proof(tree_store o)as S0;pose proof(word_raw o)as R0;pose proof(word_mem o)as M0;unfold plugged in S0,R0,M0;
 rewrite !S0,!R0,!M0 in T;change(sub_term(fun _:unit=>o)(rename Old(RadixChoiceQuery.key(Some key))))with(node(raw RadixChoicePorts.Key)[plugged o(RadixChoiceQuery.rw RadixChoicePorts.KeyWord key)])in T;
 rewrite word_raw in T;exists d;split;assumption. Qed.
Print Assumptions query.
